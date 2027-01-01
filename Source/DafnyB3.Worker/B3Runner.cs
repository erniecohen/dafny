using System.Numerics;
using System.Text;
using DafnyB3.Solver;
using OSProcesses;

namespace DafnyB3;

/// <summary>Runs the translated, checked B3 snapshot on one unit and decides its outcome.</summary>
public static class B3Runner {
  public const int MaxDiagnosticChars = 4096;
  /// <summary>
  /// The stack of the thread that runs B3 (<see cref="DeepStack"/>). B3's parser, resolver, type checker
  /// and verifier recurse on the nesting of a program, and two kinds of nesting grow with ordinary Dafny:
  /// B3's AST nests the rest of a block inside each local declaration, so the depth grows with the number
  /// of declarations in a procedure (issue 766); and a string literal of n characters is a term nested n
  /// levels deep (issue 767), for which the parser uses about 18 KB of stack per level. A thread-pool
  /// thread's stack overflowed on a method with 40 declarations and calls, and on a literal of fewer than
  /// 100 characters; this one holds literals of thousands. Only the pages in use are committed. An
  /// overflow still ends the process, which the client reports as a tool error.
  /// </summary>
  public const int StackBytes = 256 * 1024 * 1024;

  /// <summary>How long a cancelled run waits for B3 to stop, which it does at its next use of the solver.</summary>
  private static readonly TimeSpan StopGrace = TimeSpan.FromSeconds(2);

  /// <summary>
  /// Verifies one unit. Cancellation ends the run at once, with the outcome Cancelled and the solver stopped, also
  /// while B3 computes. B3 cannot be interrupted there, so its thread may outlive the call: the process must then end.
  /// </summary>
  public static async Task<(UnitResult Result, string Diagnostics, bool SolverIntact)> VerifyAsync(string source, string unit,
    SolverCommand solver, SolverOptions options, CancellationToken cancellationToken, Action? goalCompleted = null) {
    // B3 prints its diagnostics. The worker's standard output is the protocol channel, which is a raw
    // stream unaffected by Console.Out; keep a bounded copy of what B3 prints, for diagnostics only.
    var printed = new BoundedWriter(MaxDiagnosticChars);
    var previous = Console.Out;
    Console.SetOut(printed);
    OSProcessHandle.OpenBroker = () => new SolverBroker(
      () => SolverSession.StartAsync(solver, options, cancellationToken), cancellationToken, goalCompleted);
    lock (OSProcessHandle.Opened) { OSProcessHandle.Opened.Clear(); }
    Task<UnitResult>? run = null;
    try {
      run = DeepStack.RunAsync(() => Run(source, unit), StackBytes, cancellationToken);
      var result = await run.WaitAsync(cancellationToken);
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
      // A failed check can be followed by a timeout in the same unit. The verdict is still Failed,
      // and the interruption disqualifies the worker from serving another request.
      var solverIntact = brokers is [{ Interruption: null, Session.Poisoned: false, Failure: null }];
      return (result, printed.ToString(), solverIntact);
    } catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested) {
      return (new UnitResult(Outcome.Cancelled, "Cancelled"), printed.ToString(), false);
    } finally {
      OSProcessHandle.OpenBroker = null;
      SolverBroker[] brokers;
      lock (OSProcessHandle.Opened) { brokers = OSProcessHandle.Opened.ToArray(); }
      foreach (var broker in brokers) { await broker.DisposeAsync(); }
      // A solver that was starting when the run was cancelled is not among these. Its start fails, and stops it.
      if (run is { IsCompleted: false }) { await Task.WhenAny(run, Task.Delay(StopGrace)); }
      // Standard output is the protocol channel: nothing B3 still prints may reach it.
      if (run is not { IsCompleted: false }) {
        lock (OSProcessHandle.Opened) { OSProcessHandle.Opened.Clear(); }
        Console.SetOut(previous);
      }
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
      return new UnitResult(Outcome.ToolError, Rejection(outcome.dtor_error.ToVerbatimString(false)));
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

  /// <summary>
  /// Why the checked snapshot rejected the program, as one line that says what failed. The client reports only
  /// the first line of the worker's diagnostics, and a parse failure of the B3 parser spans several: a header
  /// (<c>Error:</c>), the offending source line with its number, a caret under the position, and then the
  /// messages. The source line can be long enough to push the messages past any bound, so it is replaced by
  /// its line and column, and the messages follow. Any other rejection (resolution, type checking, static
  /// consistency) is B3's own message, with its lines joined. The result is never empty.
  /// </summary>
  internal static string Rejection(string failure) {
    var lines = failure.Replace("\r\n", "\n").Split('\n');
    var parse = false;
    var parts = new List<string>();
    for (var i = 0; i < lines.Length; i++) {
      var line = lines[i].Trim();
      if (line.Length == 0) { continue; }
      if (line is "Error:" or "Fatal error:") {
        parse = true;
        continue;
      }
      // "N: <source line>" followed by a line that is only a caret, under column C of the source line.
      var colon = lines[i].IndexOf(": ", StringComparison.Ordinal);
      if (colon > 0 && lines[i][..colon].All(char.IsAsciiDigit) && i + 1 < lines.Length &&
          lines[i + 1].TrimEnd() is { Length: > 0 } caret && caret.Trim() == "^") {
        var column = caret.Length - 1 - (colon + 2);
        parts.Add($"at line {lines[i][..colon]}, column {column + 1}:");
        i++;
        continue;
      }
      parts.Add(line);
    }
    var reason = parts.Count == 0 ? "no reason given" : string.Join(" ", parts);
    var what = parse ? "B3 could not parse the program" : "B3 rejected the program";
    return Bound(what + (reason.StartsWith("at line ") ? " " : ": ") + reason);
  }

  private sealed class BoundedWriter(int limit) : TextWriter {
    private readonly StringBuilder text = new();
    public override Encoding Encoding => Encoding.UTF8;
    public override void Write(char value) {
      lock (text) { if (text.Length < limit) { text.Append(value); } }
    }
    public override string ToString() { lock (text) { return text.ToString(); } }
  }
}
