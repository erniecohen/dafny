using DafnyB3.Solver;

namespace DafnyB3;

public sealed class BrokerException(string message) : IOException(message);

/// <summary>
/// Stands between the B3 verifier and the solver. B3 writes SMT-LIB commands one at a time and reads
/// replies line by line (ExternalSolvers.Send); the broker submits each command through a lock-step
/// <see cref="SolverSession"/> instead of a raw pipe.
///
/// B3 checks every goal the same way (Solvers.SolverState.Prove): <c>(push)</c>, <c>(assert (not E))</c>,
/// <c>(check-sat)</c>, an optional <c>(get-model)</c>, then <c>(pop)</c>. The broker holds that push and
/// assertion back until it sees the check, and submits the goal E through
/// <see cref="SolverSession.CheckGoalAsync"/>, which alone can answer <c>unsat</c>. Everything else is
/// forwarded and must be acknowledged while the solver is active. After a solver interruption the
/// broker retires the process. Before another check it can start a fresh session and replay the context.
/// An invalid command sequence or an unrelated solver failure poisons the broker and stops replies.
/// </summary>
public sealed class SolverBroker : IAsyncDisposable {
  private enum Phase { Ready, Answered, ModelAnswered }

  // At most two replacement processes per unit, including unsuccessful replay attempts.
  private const int MaxRestarts = 2;

  private readonly Func<Task<SolverSession>> startSession;
  private SolverSession session;
  private readonly Queue<Func<Task>> deferred = new();
  private int restarts;
  private bool needsRestart;
  private readonly CancellationToken cancellation;
  private readonly Action? goalCompleted;
  private readonly List<GoalResult> goals = new();
  private readonly Queue<string> replies = new();
  private Phase phase = Phase.Ready;
  private bool pendingPush;
  private SExpr? pendingGoal;
  private string? failure;

  public SolverBroker(Func<Task<SolverSession>> startSession, CancellationToken cancellation, Action? goalCompleted = null) {
    this.startSession = startSession;
    session = Wait(startSession());
    this.cancellation = cancellation;
    this.goalCompleted = goalCompleted;
  }

  /// <summary>Every goal requested so far, in order, including those left inconclusive by an interruption.</summary>
  public IReadOnlyList<GoalResult> Goals => goals;
  public string? Failure => failure;
  /// <summary>Whether the broker failed because the session ended at its resource limit.</summary>
  public bool FailedAtResourceLimit { get; private set; }
  public Outcome? Interruption { get; private set; }
  public SolverSession Session => session;

  public ValueTask DisposeAsync() => session.DisposeAsync();

  public void Send(string command) {
    if (failure != null) { throw new BrokerException("Solver broker is poisoned: " + failure); }
    try {
      SendChecked(command);
    } catch (Exception error) {
      if (failure == null) { FailedAtResourceLimit = error is SolverException { ResourceLimit: true }; }
      failure ??= error is BrokerException or SolverException or ArgumentException ? error.Message : "Solver session failed";
      throw new BrokerException("Solver broker is poisoned: " + failure);
    }
  }

  /// <summary>The next reply. There is a reply only after a check or a model request.</summary>
  public string ReadLine() {
    if (failure != null) { throw new BrokerException("Solver broker is poisoned: " + failure); }
    if (!replies.TryDequeue(out var reply)) {
      failure = "Read without a pending reply";
      throw new BrokerException("Solver broker is poisoned: " + failure);
    }
    return reply;
  }

  private void SendChecked(string command) {
    var parsed = SmtReader.ParseCommand(command);
    if (parsed is not SList { Items: [SAtom { Text: var head }, ..] } list) {
      throw new BrokerException("Not an SMT-LIB command");
    }
    var items = list.Items;
    if (replies.Count != 0) { throw new BrokerException("Command sent before the previous reply was read"); }
    switch (phase) {
      case Phase.Answered when head == "get-model" && items.Count == 1:
        // The goal's scope is already closed, so there is no model to report. B3 only appends it to
        // its failure message.
        replies.Enqueue("()");
        phase = Phase.ModelAnswered;
        return;
      case Phase.Answered or Phase.ModelAnswered when head == "pop" && items.Count == 1:
        // CheckGoalAsync owns the solver-side goal scope, when the goal was submitted.
        phase = Phase.Ready;
        return;
      case Phase.Answered or Phase.ModelAnswered:
        throw new BrokerException("Expected the goal's pop after a check");
    }
    switch (head) {
      case "set-logic" or "set-option":
        Flush();
        Forward(() => session.ConfigureAsync(command, cancellation));
        return;
      case "push" when items.Count == 1:
        Flush();
        pendingPush = true;
        return;
      case "pop" when items.Count == 1:
        Flush();
        Forward(() => session.PopAsync(cancellation));
        return;
      case "declare-sort" or "declare-fun" or "declare-const":
        Flush();
        Forward(() => session.DeclareAsync(command, cancellation));
        return;
      case "assert" when items.Count == 2:
        if (pendingPush && pendingGoal == null && items[1] is SList { Items: [SAtom { Text: "not" }, var goal] }) {
          pendingGoal = goal;
          return;
        }
        Flush();
        Forward(() => session.AssertAsync(items[1].ToString(), cancellation));
        return;
      case "check-sat" when items.Count == 1:
        if (!pendingPush || pendingGoal == null) {
          throw new BrokerException("A check outside a goal scope");
        }
        var term = pendingGoal;
        pendingPush = false;
        pendingGoal = null;
        var goalId = $"goal-{goals.Count}";
        if (needsRestart) { Resume(); }
        var result = !needsRestart
          ? Wait(session.CheckGoalAsync(goalId, term.ToString(), cancellation))
          : new GoalResult(goalId, Outcome.Unknown, null, "The solver session was interrupted before this goal");
        if (result.Interrupted) { Interrupt(result.Outcome); }
        goals.Add(result);
        goalCompleted?.Invoke();
        phase = Phase.Answered;
        replies.Enqueue(result.Outcome switch {
          Outcome.Proved => "unsat",
          Outcome.Failed => "sat",
          Outcome.Unknown or Outcome.Timeout or Outcome.ResourceLimit => "unknown",
          // A cancelled or failed session gives B3 no answer at all.
          _ => throw new BrokerException("The goal's session failed: " + result.Outcome)
        });
        return;
      default:
        throw new BrokerException("Unsupported command: " + head);
    }
  }

  private void Flush() {
    if (pendingPush) {
      pendingPush = false;
      Forward(() => session.PushAsync(cancellation));
    }
    if (pendingGoal != null) {
      var goal = pendingGoal;
      pendingGoal = null;
      Forward(() => session.AssertAsync($"(not {goal})", cancellation));
    }
  }

  private void Forward(Func<Task> command) {
    if (needsRestart) {
      if (restarts < MaxRestarts) { deferred.Enqueue(command); }
      return;
    }
    try {
      command().GetAwaiter().GetResult();
    } catch (SolverInterruptedException interrupted) {
      Interrupt(interrupted.Outcome);
    }
  }

  private void Interrupt(Outcome outcome) {
    Interruption ??= outcome;
    needsRestart = true;
    if (restarts >= MaxRestarts) { deferred.Clear(); }
  }

  private void Resume() {
    if (restarts >= MaxRestarts) { return; }
    restarts++;
    session.DisposeAsync().AsTask().GetAwaiter().GetResult();
    SolverSession? replacement = null;
    try {
      replacement = Wait(startSession());
      replacement.ReplayPreambleAsync(session, cancellation).GetAwaiter().GetResult();
      session = replacement;
    } catch (SolverInterruptedException interrupted) {
      Interrupt(interrupted.Outcome);
      return;
    } finally {
      if (replacement != null && replacement != session) {
        replacement.DisposeAsync().AsTask().GetAwaiter().GetResult();
      }
    }
    needsRestart = false;
    while (!needsRestart && deferred.TryDequeue(out var command)) {
      Forward(command);
    }
  }

  // Dafny's extern methods are synchronous. The worker has no synchronization context, so waiting is safe.
  private static T Wait<T>(Task<T> task) => task.GetAwaiter().GetResult();
}
