#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reactive.Linq;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Dafny.Caching;
using VC;

namespace Microsoft.Dafny;

/// <summary>
/// The native backend owns preparation's mutating Boogie calls. Translation, synchronized
/// large-stack execution and pre-preparation printing remain owned by the front end.
/// </summary>
public sealed class BoogieVerificationBackend(ExecutionEngine engine, TaskCacheSession? resultCache = null)
  : IVerificationBackend<Boogie.Program> {
  public static VerificationPreparationRequest CreateRequest(ExecutionEngine engine,
    ResolutionResult resolution, ModuleDefinition module) => new(
    0 < engine.Options.VerifySnapshots,
    () => new BoogieVerificationBackend(engine, TaskCacheSession.For(resolution.ResolvedProgram.Options)),
    graph => {
      if (engine.Options.PrintFile != null) {
        var moduleCount = BoogieGenerator.VerifiableModules(resolution.ResolvedProgram).Count();
        var fileName = moduleCount > 1
          ? DafnyMain.BoogieProgramSuffix(engine.Options.PrintFile, module.SanitizedName)
          : engine.Options.PrintFile;
        ExecutionEngine.PrintBplFile(engine.Options, fileName, graph, false, false, engine.Options.PrettyPrint);
      }
    });

  public async Task<VerificationPreparation> PrepareAsync(Boogie.Program input, CancellationToken cancellationToken) {
    IReadOnlyList<IVerificationTask> tasks;
    try {
      tasks = await engine.GetVerificationTasks(input, cancellationToken);
    } catch (ArgumentException error) {
      // GetVerificationTasks uses ArgumentException for admission errors. Keep its original
      // exception for native consumers while making the failed state explicit at the seam.
      return VerificationPreparation.Failed(VerificationOutcome.ToolError, error);
    }
    if (resultCache != null) { tasks = tasks.Select(resultCache.Wrap).ToList(); }
    return VerificationPreparation.Ready(tasks.Select(task => new BoogieVerificationWork(task)));
  }

  /// <summary>
  /// Makes the engine's idle solver checkers forget the Boogie programs of this work, which will
  /// not be verified again (issue 241, F4 change 3). Sends the solvers nothing. Returns the
  /// number of checkers released.
  /// </summary>
  public static int ReleasePrograms(ExecutionEngine engine, IEnumerable<IVerificationWork> work) =>
    work.OfType<BoogieVerificationWork>().Select(w => w.NativeTask).OfType<VerificationTask>()
      .Select(task => task.ProcessedProgram.Program).Distinct(ReferenceEqualityComparer.Instance)
      .Sum(program => engine.CheckerPool.Release((Boogie.Program)program!));

  /// <summary>
  /// Temporary bridge for native CLI/IDE consumers. Never fabricate native objects for other
  /// backends: a failed preparation throws, and a foreign work item is rejected.
  /// </summary>
  public static IReadOnlyList<IVerificationTask> GetNativeTasks(VerificationPreparation preparation) =>
    preparation.GetWorkOrThrow().Select(work => work is BoogieVerificationWork native
      ? native.NativeTask
      : throw new InvalidOperationException("Expected Boogie verification work")).ToList();
}

/// <summary>Native evidence retains its object identity, including models and assertion batches.
/// The native task, when known, supplies a persisted task's own counterexample count and diagnostics.</summary>
public sealed record BoogieVerificationResult(VerificationRunResult NativeResult, IVerificationTask? NativeTask = null)
  : IVerificationPayload, IVerificationOutcomeLabel, IVerificationAssertionStatistics, IVerificationDiagnosticReporting {
  public string OutcomeLabel => NativeResult.Outcome.ToString();
  public bool UsesLegacyDiagnosticPolicy => true;
  public int AssertionCount => NativeResult.Asserts.Count;
  public int FailedAssertionCount => NativeTask == null
    ? NativeResult.CounterExamples.Count
    : Caching.VerificationTaskFacts.Counterexamples(NativeTask, NativeResult);

  public void ReportDiagnostics(IVerificationWork work, DafnyOptions options, string name, ErrorReporter reporter) {
    var task = BoogieVerificationReporting.GetTask(work);
    Compilation.ReportDiagnosticsInResult(options, name, BoogieGenerator.ToDafnyToken(task.Token),
      (uint)NativeResult.RunTime.TotalSeconds, NativeResult, reporter, task);
  }
}

public record AssertionBatchResult(Implementation Implementation, VerificationRunResult Result);

public sealed class BoogieVerificationWork(IVerificationTask nativeTask) : IVerificationWork {
  public IVerificationTask NativeTask { get; } = nativeTask;
  public IVerificationPayload Payload => new BoogieVerificationTask(NativeTask);
  public VerificationSource Source => SourceOf(NativeTask.ScopeId, VerificationTaskFacts.SplitIndex(NativeTask),
    NativeTask.Token, NativeTask.ScopeToken);

  /// <summary>
  /// The source of a part of a Boogie implementation: its scope is the implementation (its verbose name
  /// and token), and the Dafny member it verifies is the one the implementation's token records. Shared
  /// by every backend that verifies Boogie implementations, so their work has the same identity.
  /// </summary>
  public static VerificationSource SourceOf(string scopeId, int part, IToken token, IToken scopeToken) => new(
    new VerificationWorkId(scopeId, part), BoogieGenerator.ToDafnyToken(token), BoogieGenerator.ToDafnyToken(scopeToken)) {
    CanVerify = (scopeToken as CanVerifyOrigin)?.CanVerify,
    IsReverifiedInheritedCheck = (scopeToken as CanVerifyOrigin)?.IsReverifiedInheritedCheck ?? false
  };
  public IReadOnlyList<Function> HiddenFunctions => VerificationTaskFacts.HiddenFunctions(NativeTask).ToList();
  public VerificationWorkStatus CacheStatus => ConvertStatus(NativeTask.CacheStatus, NativeTask);
  public bool IsIdle => NativeTask.IsIdle;
  public IVerificationWork FromSeed(int seed) => new BoogieVerificationWork(NativeTask.FromSeed(seed));
  public IObservable<VerificationWorkStatus>? TryRun() => NativeTask.TryRun()?.Select(status => ConvertStatus(status, NativeTask));
  // Cancellation requests per native task, whichever adapter instance forwarded them. Begun counts
  // requests that entered Cancel; Finished counts those whose native cancel has returned.
  private sealed class CancelCounters { public int Begun; public int Finished; }
  private static readonly ConditionalWeakTable<IVerificationTask, CancelCounters> CancelRequests = new();
  private CancelCounters Requests => CancelRequests.GetValue(NativeTask, _ => new CancelCounters());
  // Audit the stream envelope while retaining native publication, prover reuse and teardown logging.
  // A run counts as cancelled if a cancel began after it started, or was still in flight when it
  // started: that cancel may reach the new run, even synchronously, before its counter moves again.
  // The counters cannot tell which run an in-flight cancel was aimed at. A cancel meant for the previous
  // run that is still in flight when this run starts therefore marks this run cancelled too. That
  // ambiguity is deliberate: reporting such a Stale ending as a tool error would be the worse mistake.
  public IObservable<VerificationWorkStatus>? TryRunForScheduling() {
    var requests = Requests;
    var finished = Volatile.Read(ref requests.Finished);
    var begun = Volatile.Read(ref requests.Begun);
    var inFlight = finished != begun;
    var source = TryRun();
    return source == null ? null
      : VerificationWorkStream.Audit(source, () => inFlight || Volatile.Read(ref requests.Begun) != begun);
  }
  public void Cancel() {
    var requests = Requests;
    Interlocked.Increment(ref requests.Begun);
    try {
      NativeTask.Cancel();
    } finally {
      Interlocked.Increment(ref requests.Finished);
    }
  }

  internal static VerificationWorkStatus ConvertStatus(IVerificationStatus status, IVerificationTask? task = null) => status switch {
    Stale => new VerificationWorkStale(),
    Queued => new VerificationWorkQueued(),
    Running => new VerificationWorkRunning(),
    Completed completed => new VerificationWorkCompleted(new VerificationWorkResult(
      ConvertOutcome(completed.Result.Outcome), null,
      new VerificationMetrics(completed.Result.ResourceCount, completed.Result.RunTime),
      new BoogieVerificationResult(completed.Result, task))),
    _ => throw new ArgumentOutOfRangeException(nameof(status), status, "Unknown Boogie verification status")
  };

  internal static VerificationOutcome ConvertOutcome(SolverOutcome outcome) => outcome switch {
    SolverOutcome.Valid => VerificationOutcome.Verified,
    SolverOutcome.Invalid => VerificationOutcome.Failed,
    SolverOutcome.Undetermined => VerificationOutcome.Inconclusive,
    SolverOutcome.TimeOut => VerificationOutcome.Timeout,
    SolverOutcome.OutOfResource => VerificationOutcome.ResourceExhaustion,
    SolverOutcome.OutOfMemory => VerificationOutcome.OutOfMemory,
    // Bounded success is distinct at the neutral seam. The native bridge preserves its
    // existing treatment by Compilation.GetOutcome without changing a shipped verdict.
    SolverOutcome.Bounded => VerificationOutcome.Bounded,
    _ => VerificationOutcome.ToolError
  };
}

/// <summary>Optional native reporting capability. No synthetic task, split or result is constructed.</summary>
public sealed record BoogieVerificationTask(IVerificationTask NativeTask) : IVerificationPayload;

/// <summary>
/// Temporary reporting bridge while native diagnostic, model, logger and gutter capabilities migrate.
/// A foreign backend is rejected explicitly rather than fabricating native evidence.
/// </summary>
public static class BoogieVerificationReporting {
  public static IVerificationTask GetTask(IVerificationWork work) =>
    work.Payload is BoogieVerificationTask native ? native.NativeTask :
      throw new InvalidOperationException("Boogie reporting requires native task evidence");

  public static VerificationRunResult GetResult(VerificationWorkResult result) =>
    result.Payload is BoogieVerificationResult native ? native.NativeResult :
      throw new InvalidOperationException("Boogie reporting requires native result evidence");

  public static VerificationTaskResult GetTaskResult(IVerificationWork work, VerificationWorkResult result) =>
    new(GetTask(work), GetResult(result));
}
