using DafnyB3.Solver;

namespace DafnyB3;

/// <summary>One solver goal as B3 reported it: whether it was a reach check, and whether B3 took it as proved.</summary>
public sealed record B3Goal(bool Refute, bool Proved);

/// <summary>B3's structured report for one procedure (Verifier.UnitReport).</summary>
public sealed record B3Report(IReadOnlyList<B3Goal> Goals, int UnreachedReach);

public sealed record UnitResult(Outcome Outcome, string Reason, long? ResourceCount = null);

/// <summary>
/// Decides one unit's outcome from B3's report and the broker's record of what the solver session
/// decided. Fail closed: only an exactly matching, nonempty account in which every goal succeeded
/// proves the unit.
/// </summary>
public static class UnitVerdict {
  public static UnitResult Decide(B3Report report, IReadOnlyList<GoalResult> session, string? brokerFailure,
    bool brokerFailedAtResourceLimit = false) {
    if (brokerFailure != null) {
      // The solver reported its resource limit exhausted, which ended the session: out of resource, never proved.
      if (brokerFailedAtResourceLimit) { return new(Outcome.ResourceLimit, brokerFailure); }
      // A goal whose deadline expired ends its session, so B3's next command fails: report the timeout.
      return session.Count != 0 && session[^1].Outcome == Outcome.Timeout
        ? new(Outcome.Timeout, $"Goal {session[^1].GoalId} exceeded its deadline and ended the session")
        : new(Outcome.ToolError, "The solver broker failed: " + brokerFailure);
    }
    if (session.FirstOrDefault(g => g.Outcome is Outcome.ToolError or Outcome.Cancelled) is { } broken) {
      return new(broken.Outcome, $"Goal {broken.GoalId}: {broken.Reason}");
    }
    // B3's account and the session's account must be the same goals, in the same order, read the same
    // way. A goal B3 counted that the session never checked, or the reverse, is a tool error.
    if (report.Goals.Count != session.Count) {
      return new(Outcome.ToolError, $"B3 reported {report.Goals.Count} goals; the solver session checked {session.Count}");
    }
    for (var i = 0; i < session.Count; i++) {
      if (report.Goals[i].Proved != (session[i].Outcome == Outcome.Proved)) {
        return new(Outcome.ToolError, $"Goal {i}: B3 and the solver session disagree");
      }
    }
    if (session.Count == 0) {
      // Nothing was submitted, so nothing was proved; but a reach statement B3 never reached has failed.
      return report.UnreachedReach != 0
        ? new(Outcome.Failed, $"{report.UnreachedReach} reach statements were not reached")
        : new(Outcome.Unsupported, "The unit produced no solver goals");
    }
    // A check succeeds only on an exact unsat. A reach statement is decided per statement, not per goal:
    // it is reached if any of its goals is satisfiable (B3 stops submitting its goals once one is), and
    // B3 counts the statements none of whose goals was (UnreachedReach). So an exact answer to a reach
    // goal is never a failure by itself. Unknown, a timeout or a limit is never success, whatever the
    // polarity: B3 counts a reach statement as reached on an unknown, so an undecided goal must block Proved.
    var failed = new List<int>();
    Outcome? inconclusive = null;
    for (var i = 0; i < session.Count; i++) {
      var outcome = session[i].Outcome;
      if (report.Goals[i].Refute) {
        if (outcome is Outcome.Proved or Outcome.Failed) { continue; }
      } else {
        if (outcome == Outcome.Proved) { continue; }
        if (outcome == Outcome.Failed) { failed.Add(i); continue; }
      }
      inconclusive ??= outcome;
    }
    if (failed.Count != 0 || report.UnreachedReach != 0) {
      return new(Outcome.Failed, $"{failed.Count} goals failed; {report.UnreachedReach} reach statements were not reached");
    }
    if (inconclusive is { } other) {
      return new(other, "A goal was not decided");
    }
    return new(Outcome.Proved, $"{session.Count} goals proved");
  }
}
