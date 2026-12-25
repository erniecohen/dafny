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
/// forwarded and must be acknowledged. A check in any other shape, a command B3 never sends, or any
/// session failure poisons the broker: every later command fails and no further reply is produced, so B3
/// can never read an answer that the session did not give for exactly its goal.
/// </summary>
public sealed class SolverBroker {
  private enum Phase { Ready, Answered, ModelAnswered }

  private readonly SolverSession session;
  private readonly CancellationToken cancellation;
  private readonly Action? goalCompleted;
  private readonly List<GoalResult> goals = new();
  private readonly Queue<string> replies = new();
  private Phase phase = Phase.Ready;
  private bool pendingPush;
  private SExpr? pendingGoal;
  private string? failure;

  public SolverBroker(SolverSession session, CancellationToken cancellation, Action? goalCompleted = null) {
    this.session = session;
    this.cancellation = cancellation;
    this.goalCompleted = goalCompleted;
  }

  /// <summary>Every goal checked so far, in order, as the session decided it.</summary>
  public IReadOnlyList<GoalResult> Goals => goals;
  public string? Failure => failure;
  /// <summary>Whether the broker failed because the session ended at its resource limit.</summary>
  public bool FailedAtResourceLimit { get; private set; }
  public SolverSession Session => session;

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
    var parsed = SmtReader.ParseSingle(command);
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
        // CheckGoalAsync popped the goal's scope itself; B3's matching pop is already done.
        phase = Phase.Ready;
        return;
      case Phase.Answered or Phase.ModelAnswered:
        throw new BrokerException("Expected the goal's pop after a check");
    }
    switch (head) {
      case "set-logic" or "set-option":
        Flush();
        Wait(session.ConfigureAsync(command, cancellation));
        return;
      case "push" when items.Count == 1:
        Flush();
        pendingPush = true;
        return;
      case "pop" when items.Count == 1:
        Flush();
        Wait(session.PopAsync(cancellation));
        return;
      case "declare-sort" or "declare-fun" or "declare-const":
        Flush();
        Wait(session.DeclareAsync(command, cancellation));
        return;
      case "assert" when items.Count == 2:
        if (pendingPush && pendingGoal == null && items[1] is SList { Items: [SAtom { Text: "not" }, var goal] }) {
          pendingGoal = goal;
          return;
        }
        Flush();
        Wait(session.AssertAsync(items[1].ToString(), cancellation));
        return;
      case "check-sat" when items.Count == 1:
        if (!pendingPush || pendingGoal == null) {
          throw new BrokerException("A check outside a goal scope");
        }
        var term = pendingGoal;
        pendingPush = false;
        pendingGoal = null;
        var result = Wait(session.CheckGoalAsync($"goal-{goals.Count}", term.ToString(), cancellation));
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
      Wait(session.PushAsync(cancellation));
    }
    if (pendingGoal != null) {
      var goal = pendingGoal;
      pendingGoal = null;
      Wait(session.AssertAsync($"(not {goal})", cancellation));
    }
  }

  // Dafny's extern methods are synchronous. The worker has no synchronization context, so waiting is safe.
  private static void Wait(Task task) => task.GetAwaiter().GetResult();
  private static T Wait<T>(Task<T> task) => task.GetAwaiter().GetResult();
}
