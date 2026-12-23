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
    return UnitVerdict.Decide(report, brokers[0].Goals, brokers[0].Failure, brokers[0].FailedAtResourceLimit);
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
