#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reactive.Linq;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Dafny;
using Bpl = Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>
/// The B3 verification of <c>dafny build</c>, <c>run</c>, <c>test</c> and <c>translate</c>. It takes the same
/// shared translation of the same resolved program that the command then compiles, in place of the native
/// verification of that pipeline, and never creates a native verification task or prover. Each selected
/// implementation is one work item, as under <c>dafny verify</c>, and the run is verified exactly when every
/// item is.
/// </summary>
public static class B3ProgramVerification {

  public sealed record Result(bool Verified, IDictionary<string, PipelineStatistics> ModuleStatistics,
    IReadOnlyList<VerificationWorkItemResult> WorkResults);

  public static async Task<Result> VerifyAsync(DafnyOptions options, ErrorReporter reporter,
    IReadOnlyList<Tuple<string, Bpl.Program>> programs) {
    // One configuration, so one worker capacity, across all modules.
    var configuration = B3Configuration.For(options);
    var modules = programs.Select(module => VerifyModuleAsync(options, configuration, module.Item2)).ToList();
    await Task.WhenAll(modules);

    var verified = true;
    var statistics = new Dictionary<string, PipelineStatistics>();
    var workResults = new List<VerificationWorkItemResult>();
    for (var index = 0; index < programs.Count; index++) {
      var moduleName = programs[index].Item1;
      var module = modules[index].Result;
      var moduleStatistics = new PipelineStatistics();
      statistics[moduleName] = moduleStatistics;
      if (module.PreparationError is { } error) {
        verified = false;
        moduleStatistics.SolverExceptionCount++;
        reporter.Error(MessageSource.Verifier, Microsoft.Dafny.Token.Cli,
          $"The B3 backend could not prepare module {moduleName}: {error.Message}");
        continue;
      }
      // As in dafny verify, the diagnostics of a unit are reported in source order.
      var batch = new BatchErrorReporter(options);
      foreach (var work in module.WorkResults) {
        work.ReportDiagnostics(options, work.Task.Source.Id.Scope, batch);
        verified &= work.Result.IsVerified;
        Count(moduleStatistics, work.Result);
      }
      foreach (var diagnostic in batch.AllMessages.Order()) {
        reporter.MessageCore(diagnostic);
      }
      workResults.AddRange(module.WorkResults);
    }
    return new Result(verified, statistics, workResults);
  }

  private sealed record ModuleResult(Exception? PreparationError, IReadOnlyList<VerificationWorkItemResult> WorkResults);

  private static async Task<ModuleResult> VerifyModuleAsync(DafnyOptions options, B3Configuration configuration,
    Bpl.Program program) {
    var preparation = await new B3VerificationBackend(options, configuration).PrepareAsync(program, CancellationToken.None);
    if (!preparation.IsReady) {
      return new ModuleResult(preparation.Error, []);
    }
    var work = preparation.GetWorkOrThrow();
    return new ModuleResult(null, await Task.WhenAll(work.Select(RunAsync)));
  }

  /// <summary>One terminal result per item; a failure to produce one is a tool error, never success.</summary>
  public static async Task<VerificationWorkItemResult> RunAsync(IVerificationWork work) {
    try {
      var statuses = work.TryRunForScheduling() ??
                     throw new InvalidOperationException("the B3 work item did not start");
      var last = await statuses.LastOrDefaultAsync();
      if (last is VerificationWorkCompleted completed) {
        return new VerificationWorkItemResult(work, completed.Result);
      }
      throw new InvalidOperationException("the B3 work item ended without a result");
    } catch (Exception error) when (error is not OutOfMemoryException) {
      return new VerificationWorkItemResult(work, new VerificationWorkResult(VerificationOutcome.ToolError,
        Payload: new RunFailure(error.Message)));
    }
  }

  private sealed record RunFailure(string Reason) : IVerificationPayload, IVerificationDiagnosticReporting {
    public void ReportDiagnostics(IVerificationWork work, DafnyOptions options, string name, ErrorReporter reporter) =>
      reporter.Error(MessageSource.Verifier, work.Source.Origin, $"The B3 backend could not verify {name}: {Reason}");
  }

  /// <summary>The counts of the <c>dafny verify</c> summary, in the native trailer of the compiling commands.</summary>
  private static void Count(PipelineStatistics statistics, VerificationWorkResult result) {
    var counts = result.Payload as IVerificationAssertionStatistics;
    switch (result.Outcome) {
      case VerificationOutcome.Verified:
        statistics.VerifiedCount++;
        break;
      case VerificationOutcome.Failed:
        statistics.ErrorCount += counts?.FailedAssertionCount ?? 1;
        break;
      case VerificationOutcome.Timeout:
        statistics.TimeoutCount++;
        break;
      case VerificationOutcome.OutOfMemory:
        statistics.OutOfMemoryCount++;
        break;
      case VerificationOutcome.ResourceExhaustion:
        statistics.OutOfResourceCount++;
        break;
      case VerificationOutcome.Inconclusive:
        statistics.InconclusiveCount++;
        break;
      default:
        // Unsupported, cancelled and tool-error outcomes cannot disappear as success.
        statistics.SolverExceptionCount++;
        break;
    }
  }
}
