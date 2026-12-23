using System.Text;
using DafnyB3.Solver;
using OSProcesses;

namespace DafnyB3;

/// <summary>Runs the translated, checked B3 snapshot on one unit and decides its outcome.</summary>
public static class B3Runner {
  public const int MaxDiagnosticChars = 4096;

  public static async Task<(UnitResult Result, string Diagnostics)> VerifyAsync(string source, string unit,
    SolverCommand solver, SolverOptions options, CancellationToken cancellationToken) {
    // B3 prints its diagnostics. The worker's standard output is the protocol channel, which is a raw
    // stream unaffected by Console.Out; keep a bounded copy of what B3 prints, for diagnostics only.
    var printed = new BoundedWriter(MaxDiagnosticChars);
    var previous = Console.Out;
    Console.SetOut(printed);
    OSProcessHandle.OpenBroker = () => new SolverBroker(
      SolverSession.StartAsync(solver, options, cancellationToken).GetAwaiter().GetResult(), cancellationToken);
    lock (OSProcessHandle.Opened) { OSProcessHandle.Opened.Clear(); }
    try {
      var result = await Task.Run(() => Run(source, unit), cancellationToken);
      SolverBroker[] brokers;
      lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); }
      // There is exactly one session in a worker unit. A poisoned or missing session has no final count.
      if (brokers is [{ Session.Poisoned: false } broker]) {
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
      foreach (var broker in brokers) { await broker.Session.DisposeAsync(); }
    }
  }

  private static UnitResult Run(string source, string unit) {
    Std.Wrappers._IResult<Verifier._IUnitReport, Dafny.ISequence<Dafny.Rune>> outcome;
    try {
      outcome = B3Unit.__default.VerifyUnit(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(source),
        Dafny.Sequence<Dafny.Rune>.UnicodeFromString(unit));
    } catch (Exception error) {
      // A runtime guard of the checked snapshot halted (or the translation failed at run time).
      // Use the method and exception type since a generated halt message can contain a build path.
      return new UnitResult(Outcome.ToolError, $"B3 runtime failed in {error.TargetSite?.Name ?? "VerifyUnit"} ({error.GetType().Name})");
    }
    if (outcome.is_Failure) {
      var reason = outcome.dtor_error.ToVerbatimString(false);
      return new UnitResult(Outcome.ToolError, string.IsNullOrWhiteSpace(reason)
        ? "B3 rejected the unit without a diagnostic"
        : Bound(reason));
    }
    SolverBroker[] brokers;
    lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); }
    if (brokers.Length != 1) {
      return new UnitResult(Outcome.ToolError, $"B3 opened {brokers.Length} solver sessions for one unit");
    }
    var value = outcome.dtor_value;
    var goals = value.dtor_goals.CloneAsArray().Select(g => new B3Goal(g.dtor_refute, g.dtor_result.is_Proved)).ToList();
    var report = new B3Report(goals, (int)value.dtor_unreachedReach);
    return UnitVerdict.Decide(report, brokers[0].Goals, brokers[0].Failure, brokers[0].FailedAtResourceLimit);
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
