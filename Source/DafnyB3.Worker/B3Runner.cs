using System.Numerics;
using System.Text;
using DafnyB3.Solver;
using OSProcesses;

namespace DafnyB3;

/// <summary>Runs the translated, checked B3 snapshot on one unit and decides its outcome.</summary>
public static class B3Runner {
  public const int MaxDiagnosticChars = 4096;

  /// <summary>
  /// The stack of the thread that runs B3. B3's AST nests the rest of a block inside each local
  /// declaration, and its parser, resolver, type checker and verifier recurse on that nesting, so their
  /// depth grows with the number of declarations in a procedure (issue 766). A thread-pool thread's
  /// stack overflowed on a method with 40 declarations and calls. Only the pages in use are committed.
  /// An overflow still ends the process, which the client reports as a tool error.
  /// </summary>
  public const int StackBytes = 256 * 1024 * 1024;

  public static async Task<(UnitResult Result, string Diagnostics)> VerifyAsync(string source, string unit,
    SolverCommand solver, SolverOptions options, CancellationToken cancellationToken, Action? goalCompleted = null) {
    // B3 prints its diagnostics. The worker's standard output is the protocol channel, which is a raw
    // stream unaffected by Console.Out; keep a bounded copy of what B3 prints, for diagnostics only.
    var printed = new BoundedWriter(MaxDiagnosticChars);
    var previous = Console.Out;
    Console.SetOut(printed);
    OSProcessHandle.OpenBroker = () => new SolverBroker(
      () => SolverSession.StartAsync(solver, options, cancellationToken), cancellationToken, goalCompleted);
    lock (OSProcessHandle.Opened) { OSProcessHandle.Opened.Clear(); }
    try {
      var result = await RunOnLargeStack(source, unit, cancellationToken);
      SolverBroker[] brokers;
      lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); }
      // A unit with an interruption cannot report the cumulative count from just its last process.
      if (brokers is [{ Interruption: null, Session.Poisoned: false } broker]) {
        try {
          result = result with { ResourceCount = await broker.Session.GetResourceCountAsync(cancellationToken) };
        } catch (Exception) {
          // An interrupted statistics exchange cannot supply a count. The proof still requires a clean close.
        }
      }
      if (result.Outcome == Outcome.Proved) {
        // A proof also needs a clean end of the session: an acknowledged exit, end of output, status zero.
        try {
          await brokers.Single().Session.CloseAsync(cancellationToken);
        } catch (Exception) {
          result = new UnitResult(Outcome.ToolError, "The solver session did not close cleanly");
        }
      }
      return (result, printed.ToString());
    } catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested) {
      return (new UnitResult(Outcome.Cancelled, "Cancelled"), printed.ToString());
    } finally {
      Console.SetOut(previous);
      OSProcessHandle.OpenBroker = null;
      SolverBroker[] brokers;
      lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); OSProcessHandle.Opened.Clear(); }
      foreach (var broker in brokers) { await broker.DisposeAsync(); }
    }
  }

  private static Task<UnitResult> RunOnLargeStack(string source, string unit, CancellationToken cancellationToken) {
    cancellationToken.ThrowIfCancellationRequested();
    var completion = new TaskCompletionSource<UnitResult>(TaskCreationOptions.RunContinuationsAsynchronously);
    var thread = new Thread(() => {
      try {
        completion.SetResult(Run(source, unit));
      } catch (Exception e) {
        completion.SetException(e);
      }
    }, StackBytes) { IsBackground = true, Name = "B3 unit" };
    thread.Start();
    return completion.Task;
  }

  private static UnitResult Run(string source, string unit) {
    Std.Wrappers._IResult<Verifier._IUnitReport, Dafny.ISequence<Dafny.Rune>> outcome;
    try {
      outcome = B3Unit.__default.VerifyUnit(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(source),
        Dafny.Sequence<Dafny.Rune>.UnicodeFromString(unit));
    } catch (Exception) {
      // A runtime guard of the checked snapshot halted (or the translation failed at run time).
      return new UnitResult(Outcome.ToolError, "B3 halted");
    }
    if (outcome.is_Failure) {
      return new UnitResult(Outcome.ToolError, Bound(outcome.dtor_error.ToVerbatimString(false)));
    }
    SolverBroker[] brokers;
    lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); }
    if (brokers.Length != 1) {
      return new UnitResult(Outcome.ToolError, $"B3 opened {brokers.Length} solver sessions for one unit");
    }
    var value = outcome.dtor_value;
    var goals = value.dtor_goals.CloneAsArray().Select(g => new B3Goal(g.dtor_refute, g.dtor_result.is_Proved)).ToList();
    var report = new B3Report(goals, (int)value.dtor_unreachedReach);
    var broker = brokers[0];
    var session = broker.Goals;
    var result = UnitVerdict.Decide(report, session, broker.Failure, broker.FailedAtResourceLimit, broker.Interruption);
    if (result.Outcome is Outcome.Failed or Outcome.Unknown) {
      // If several paths fail the same check, report the first failed goal in traversal order.
      var returnPaths = value.dtor_returnPaths;
      for (var i = 0; i < session.Count; i++) {
        var ordinal = new BigInteger(i);
        if (goals[i].Refute || session[i].Outcome != result.Outcome || !returnPaths.Contains(ordinal)) { continue; }
        var label = Dafny.Map<BigInteger, Dafny.ISequence<Dafny.Rune>>.Select(returnPaths, ordinal).ToVerbatimString(false);
        if (label.StartsWith(Protocol.ReturnPathLabelPrefix, StringComparison.Ordinal) &&
            int.TryParse(label.AsSpan(Protocol.ReturnPathLabelPrefix.Length), out var path) && path >= 0) {
          return result with { ReturnPath = path };
        }
      }
    }
    return result;
  }

  private static string Bound(string text) => text.Length <= 512 ? text : text[..512];

  private sealed class BoundedWriter(int limit) : TextWriter {
    private readonly StringBuilder text = new();
    public override Encoding Encoding => Encoding.UTF8;
    public override void Write(char value) {
      lock (text) { if (text.Length < limit) { text.Append(value); } }
    }
    public override string ToString() { lock (text) { return text.ToString(); } }
  }
}
