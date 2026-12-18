extern alias LegacyAsyncLinq;

#nullable enable
using System;
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using System.Reactive.Subjects;
using System.Threading;
using System.Threading.Tasks;
using DafnyB3.Backend;
using DafnyCore;
using DafnyCore.Options;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using Microsoft.Dafny.Compilers;

namespace Microsoft.Dafny;

public static class VerifyCommand {

  static VerifyCommand() {
    // Note these don't need checks because they are only "dafny verify" options;
    // they can't be specified when building a doo file.
    OptionRegistry.RegisterOption(FilterSymbol, OptionScope.Cli);
    OptionRegistry.RegisterOption(FilterPosition, OptionScope.Cli);
    OptionRegistry.RegisterOption(FilterPositionBatch, OptionScope.Cli);
    OptionRegistry.RegisterOption(VerificationModuleWindow, OptionScope.Cli);
    OptionRegistry.RegisterOption(VerificationModuleWindowMemory, OptionScope.Cli);
    OptionRegistry.RegisterOption(ReleaseVerifiedModules, OptionScope.Cli);
    OptionRegistry.RegisterOption(PerformanceStatisticsOption, OptionScope.Cli);
    OptionRegistry.RegisterOption(BatchGc, OptionScope.Cli);
    OptionRegistry.RegisterOption(ServerGcMemory, OptionScope.Cli);
  }

  public static readonly Option<bool> BatchGc = new("--batch-gc",
    "Run verification in a process configured at startup with background garbage collection disabled. " +
    "This favors throughput over responsiveness on allocation-heavy projects. " +
    "Requires the command-line executable. Default: false.") {
    IsHidden = true
  };

  public static readonly Option<uint> ServerGcMemory = new("--server-gc-memory", () => 0,
    "With --batch-gc, use at most two server garbage-collector heaps with this managed heap limit in MiB. " +
    "The limit includes GC bookkeeping, not total process memory. Requires the command-line executable. " +
    "With a module window greater than 1, also specify --verification-module-window-memory explicitly. " +
    "0 leaves the collector unchanged; a positive limit must be at least 256 MiB.") {
    ArgumentHelpName = "MiB",
    IsHidden = true
  };

  public static readonly Option<int> PerformanceStatisticsOption = new("--performance-stats",
    "Report a summary of the verification performance. " +
    "The given argument is used to divide all the output with, which can help ignore small differences.") {
    IsHidden = true
  };
  public static readonly Option<string> FilterSymbol = new("--filter-symbol",
    @"Filter what gets verified by selecting only symbols whose fully qualified name contains the given argument, for example: ""--filter-symbol=MyNestedModule.MyFooFunction"". Place a dot at the end of the argument to indicate the symbol name must end like this, which can be useful if one symbol name is a prefix of another.");

  public static readonly Option<string> FilterPosition = new("--filter-position",
    @"Filter what gets verified based on a source location. The location is specified as a file path suffix, optionally followed by a colon and a line number or line range. For example, `dafny verify dfyconfig.toml --filter-position=source1.dfy:5-7` will only verify things that between (and including) line 5 and 7 in the file `source1.dfy`. You can also use `:5`, `:5-`, `:-5` to specify individual lines or open ranges. In combination with `--isolate-assertions`, individual assertions can be verified by filtering on the line that contains them. When processing a single file, the filename can be skipped, for example: `dafny verify MyFile.dfy --filter-position=:23`");

  public static readonly Option<IList<string>> FilterPositionBatch = new("--filter-position-batch", () => new List<string>(),
    "Resolve the program once and verify a sequence of position filters in order. Repeat this option once per filter, using the same syntax as --filter-position. Duplicate and overlapping filters are verified again with fresh proof tasks; with --verification-cache, each request reads and writes that cache as a separate --filter-position run would. Inputs and all other options stay fixed for this invocation; the prelude is captured before the first request. Changes require a new invocation. Reports one summary per filter and a combined verification log. Cannot be combined with --filter-position.") {
    ArgumentHelpName = "position",
    Arity = ArgumentArity.OneOrMore,
    AllowMultipleArgumentsPerToken = false
  };

  public static readonly Option<uint> VerificationModuleWindow = new("--verification-module-window", () => 1,
    "Keep up to the given number of modules in verification at once. With 1, the default, a module's symbols all finish before the next module's are started. A larger value lets the translation and verification of later modules overlap with earlier ones; results, diagnostics and status lines are still reported in the same order (batch progress lines may interleave), and solver capacity is still set by --cores. A module is admitted only while the managed heap is below --verification-module-window-memory.") {
    ArgumentHelpName = "count"
  };

  public static readonly Option<uint> VerificationModuleWindowMemory = new("--verification-module-window-memory", () => 0,
    "With --verification-module-window greater than 1, admit another module only while the managed heap, including garbage not yet collected, is below this many MiB, or when no admitted module is waiting to be reported. 0, the default, means half of the memory available to the process.") {
    ArgumentHelpName = "MiB"
  };

  public static readonly Option<bool> ReleaseVerifiedModules = new("--release-verified-modules",
    "Once a module is verified and its results reported, drop the bodies of its methods, lemmas, constructors and iterators, so that the memory they hold can be reused for later modules. Output is unchanged. Any later read of a dropped body throws an exception. Cannot be combined with --filter-position-batch or --verification-coverage-report, which read the program again after a module is reported.");

  public static Command Create() {
    var result = new Command("verify", "Verify the program.");
    result.AddArgument(DafnyCommands.FilesArgument);
    foreach (var option in VerifyOptions) {
      result.AddOption(option);
    }
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, (options, _) => HandleVerification(options));
    return result;
  }

  private static IReadOnlyList<Option> VerifyOptions =>
    new Option[] {
        PerformanceStatisticsOption,
        BatchGc,
        ServerGcMemory,
        CommonOptionBag.TranslationCache,
        CommonOptionBag.TranslationGlobalInputs,
        CommonOptionBag.OptimizeTranslationCopy,
        CommonOptionBag.PersistentTranslation,
        CommonOptionBag.ReleaseCacheRecordings,
        CommonOptionBag.PersistentTranslationAudit,
        CommonOptionBag.PersistentIdeReports,
        CommonOptionBag.PersistentCounterexamples,
        CommonOptionBag.TranslationWorkers,
        CommonOptionBag.TranslationWorkersStress,
        CommonOptionBag.ReadyModuleVerification,
        FilterSymbol,
        FilterPosition,
        FilterPositionBatch,
        VerificationModuleWindow,
        VerificationModuleWindowMemory,
        ReleaseVerifiedModules,
        DafnyFile.DoNotVerifyDependencies
      }.Concat(DafnyB3.Backend.B3Options.All).Concat(DafnyCommands.VerificationOptions).
      Concat(DafnyCommands.ConsoleOutputOptions).
      Concat(DafnyCommands.ResolverOptions).ToList();

  public static Task<int> HandleVerification(DafnyOptions options) =>
    VerificationGc.RunVerification(options, () => HandleVerificationCore(options));

  private static async Task<int> HandleVerificationCore(DafnyOptions options) {
    var batch = options.GetOrOptionDefault(FilterPositionBatch).ToArray();
    string? conflict = null;
    if (options.Get(CommonOptionBag.ReadyModuleVerification) &&
        (options.Get(CommonOptionBag.TranslationWorkers) <= 1 || options.Get(VerificationModuleWindow) <= 1 ||
         !options.RestartProverPerVC)) {
      conflict = "--ready-module-verification requires --translation-workers and --verification-module-window greater than 1, and --boogie /restartProver";
    } else if (batch.Length != 0 && options.Get(FilterPosition) != null) {
      conflict = "--filter-position-batch cannot be combined with --filter-position";
    } else if (options.Get(ReleaseVerifiedModules) && batch.Length != 0) {
      conflict = "--release-verified-modules cannot be combined with --filter-position-batch";
    } else if (options.Get(ReleaseVerifiedModules) && options.Get(CommonOptionBag.VerificationCoverageReport) != null) {
      conflict = "--release-verified-modules cannot be combined with --verification-coverage-report";
    }
    if (conflict != null) {
      ErrorReporter reporter = options.DiagnosticsFormat switch {
        DafnyOptions.DiagnosticsFormats.PlainText => new ConsoleErrorReporter(options),
        DafnyOptions.DiagnosticsFormats.JSON => new JsonConsoleErrorReporter(options),
        _ => throw new ArgumentOutOfRangeException()
      };
      reporter.Error(MessageSource.Project, Token.Cli, conflict);
      return (int)ExitValue.PREPROCESSING_ERROR;
    }

    if (options.Get(CommonOptionBag.PersistentTranslation)) {
      // The options each persistent table keys, for the option classification test.
      PipelineProfile.For(options)?.Point("persistent-options",
        Caching.PersistentCacheOptions.StageDigests(options).ToDictionary(p => p.Key, p => (object?)p.Value));
    }

    if (options.Get(CommonOptionBag.VerificationCoverageReport) != null) {
      options.TrackVerificationCoverage = true;
    }

    var windowMemoryMiB = options.Get(VerificationModuleWindowMemory);
    if (windowMemoryMiB > 0) {
      VerificationPreparationPipeline.SetMemoryBudget(options, windowMemoryMiB * 1024L * 1024L);
    }
    var compilation = CliCompilation.Create(options);
    compilation.Start();

    var resolution = await compilation.Resolution;

    if (batch.Length != 0) {
      if (resolution is { HasErrors: false, CanVerifies: not null }) {
        await HandleBatch(compilation, resolution, batch);
      }
      return Finish(options, await compilation.GetAndReportExitCode());
    }

    if (resolution != null) {
      Subject<CanVerifyResult> verificationResults = new();

      ReportVerificationDiagnostics(compilation, verificationResults);
      var verificationSummarized = ReportVerificationSummary(compilation, verificationResults);
      var proofDependenciesReported = ReportProofDependencies(compilation, resolution, verificationResults);
      var verificationResultsLogged = LogVerificationResults(compilation, resolution, verificationResults);
      LegacyAsyncLinq::System.Linq.AsyncEnumerable.ToObservable(compilation.VerifyAllLazily())
        .Subscribe(verificationResults);
      await verificationSummarized;
      await verificationResultsLogged;
      await proofDependenciesReported;
    }

    return Finish(options, await compilation.GetAndReportExitCode());
  }

  /// <summary>Records the result cache's counters, for a batch as for a single request.</summary>
  private static int Finish(DafnyOptions options, int exitCode) {
    if (Caching.TaskCacheSession.TryFor(options) is { } cache) {
      PipelineProfile.For(options)?.Point("result-cache", new Dictionary<string, object?> {
        ["solverStarts"] = cache.SolverStarts, ["solverVersionProbes"] = options.VerificationCacheVersionProbes, ["hits"] = cache.Hits,
        ["publications"] = cache.Publications, ["fallbacks"] = cache.Fallbacks, ["conflicts"] = cache.Conflicts,
        ["releasedRecordings"] = cache.ReleasedRecordings,
        ["releasedReporters"] = cache.ReleasedReporters,
        ["bypassReason"] = cache.LastBypassReason, ["imagesHashed"] = Caching.TaskCacheSession.ImagesHashed,
        ["imageDigestsRemembered"] = Caching.TaskCacheSession.ImageDigestsRemembered
      });
    }
    if (Caching.PersistentModuleCache.TryFor(options) is { } persistent) {
      PipelineProfile.For(options)?.Point("persistent-translation", new Dictionary<string, object?> {
        ["keyHits"] = persistent.KeyHits, ["graphHits"] = persistent.GraphHits, ["misses"] = persistent.Misses,
        ["translationPublications"] = persistent.TranslationPublications, ["manifestPublications"] = persistent.ManifestPublications,
        ["bypasses"] = persistent.Bypasses, ["auditChecks"] = persistent.AuditChecks, ["auditMismatches"] = persistent.AuditMismatches,
        ["bypassReason"] = persistent.LastBypassReason, ["unrecorded"] = persistent.UnrecordedReasons
      });
    }
    PipelineProfile.For(options)?.Finish("verify");
    return exitCode;
  }

  private static async Task HandleBatch(CliCompilation compilation, ResolutionResult resolution,
    IReadOnlyList<string> filters) {
    using Subject<CanVerifyResult> allResults = new();
    ReportVerificationDiagnostics(compilation, allResults);
    var proofDependenciesReported = ReportProofDependencies(compilation, resolution, allResults);
    var resultsLogged = LogVerificationResults(compilation, resolution, allResults);

    try {
      for (var index = 0; index < filters.Count; index++) {
        compilation.Compilation.CancellationToken.ThrowIfCancellationRequested();
        if (compilation.Options.Verbosity > CoreOptions.VerbosityLevel.Quiet) {
          await compilation.Options.OutputWriter.Status(
            $"Starting verification request {index + 1}/{filters.Count}: {filters[index]}");
        }
        using Subject<CanVerifyResult> requestResults = new();
        var summarized = ReportVerificationSummary(compilation, requestResults);
        try {
          await foreach (var result in compilation.VerifyAllLazily(
                           filterPosition: filters[index], repeatVerification: true)) {
            allResults.OnNext(result);
            requestResults.OnNext(result);
          }
          requestResults.OnCompleted();
        } catch (Exception exception) {
          requestResults.OnError(exception);
          await summarized; // Propagate failures rather than reporting an incomplete request as successful.
          throw;
        }
        await summarized;
      }
      allResults.OnCompleted();
    } catch {
      // Finish the log of completed results, while propagating the exception as
      // a failed invocation. Diagnostic observers must not keep log tasks waiting.
      allResults.OnCompleted();
      throw;
    } finally {
      await Task.WhenAll(resultsLogged, proofDependenciesReported);
    }
  }

  public static async Task ReportVerificationSummary(
    CliCompilation cliCompilation,
    IObservable<CanVerifyResult> verificationResults) {
    var statistics = new VerificationStatistics();
    int missingResources = 0;
    int missingAssertionCounts = 0;

    verificationResults.Subscribe(result => {
      foreach (var taskResult in result.WorkResults) {
        var runResult = taskResult.Result;
        if (runResult.Metrics?.ResourceCount is { } resources) {
          Interlocked.Add(ref statistics.TotalResourcesUsed, resources);
          lock (statistics) {
            statistics.MaxVcResourcesUsed = Math.Max(statistics.MaxVcResourcesUsed, resources);
          }
        } else {
          Interlocked.Exchange(ref missingResources, 1);
        }
        var counts = runResult.Payload as IVerificationAssertionStatistics;
        if (counts == null) { Interlocked.Exchange(ref missingAssertionCounts, 1); }
        switch (runResult.Outcome) {
          case VerificationOutcome.Verified:
          case VerificationOutcome.Bounded when runResult.Payload is
              IVerificationDiagnosticReporting { UsesLegacyDiagnosticPolicy: true }:
            // Preserve the native CLI's historical bounded summary without conferring proof success.
            Interlocked.Increment(ref statistics.VerifiedSymbols);
            if (counts != null) { Interlocked.Add(ref statistics.VerifiedAssertions, counts.AssertionCount); }
            break;
          case VerificationOutcome.Failed:
            if (counts != null) {
              Interlocked.Add(ref statistics.VerifiedAssertions, counts.AssertionCount - counts.FailedAssertionCount);
            }
            Interlocked.Add(ref statistics.ErrorCount, counts?.FailedAssertionCount ?? 1);
            break;
          case VerificationOutcome.Timeout:
            Interlocked.Increment(ref statistics.TimeoutCount);
            break;
          case VerificationOutcome.OutOfMemory:
            Interlocked.Increment(ref statistics.OutOfMemoryCount);
            break;
          case VerificationOutcome.ResourceExhaustion:
            Interlocked.Increment(ref statistics.OutOfResourceCount);
            break;
          case VerificationOutcome.Inconclusive:
            Interlocked.Increment(ref statistics.InconclusiveCount);
            break;
          default:
            // Unsupported, cancelled, tool-error and unknown outcomes cannot disappear as success.
            Interlocked.Increment(ref statistics.SolverExceptionCount);
            break;
        }
      }
    }, e => {
      Interlocked.Increment(ref statistics.SolverExceptionCount);
    });
    await verificationResults.WaitForComplete();
    await WriteTrailer(cliCompilation, statistics, missingAssertionCounts == 0);
    var performanceStatisticsDivisor = cliCompilation.Options.Get(PerformanceStatisticsOption);
    if (performanceStatisticsDivisor != 0 && missingResources != 0) {
      await cliCompilation.Options.OutputWriter.Status("Proof resource counts are unavailable for some verification work");
    } else if (performanceStatisticsDivisor != 0) {
      decimal Round(long number) {
        // Rounding may cross long.MaxValue even when the exact count fits in a long.
        var numberForUpRounding = (decimal)number + performanceStatisticsDivisor / 2;
        return decimal.Truncate(numberForUpRounding / performanceStatisticsDivisor) * performanceStatisticsDivisor;
      }
      var output = cliCompilation.Options.OutputWriter;
      await output.Status($"Total resources used is {Round(statistics.TotalResourcesUsed)}");
      await output.Status($"Max resources used by VC is {Round(statistics.MaxVcResourcesUsed)}");
    }
  }

  private static async Task WriteTrailer(CliCompilation cliCompilation,
    VerificationStatistics statistics, bool hasAssertionCounts) {
    if (cliCompilation.Options.Verbosity <= CoreOptions.VerbosityLevel.Quiet) {
      return;
    }

    if (!cliCompilation.DidVerification) {
      return;
    }

    var output = cliCompilation.Options.OutputWriter;

    await using var trailer = output.StatusWriter();
    await trailer.WriteLineAsync();

    if (cliCompilation.VerifiedAssertions && hasAssertionCounts) {
      await trailer.WriteAsync($"{cliCompilation.Options.DescriptiveToolName} finished with {statistics.VerifiedAssertions} assertions verified, {statistics.ErrorCount} error{Util.Plural(statistics.ErrorCount)}");
    } else {
      await trailer.WriteAsync($"{cliCompilation.Options.DescriptiveToolName} finished with {statistics.VerifiedSymbols} verified, {statistics.ErrorCount} error{Util.Plural(statistics.ErrorCount)}");
    };
    if (cliCompilation.VerifiedAssertions && !hasAssertionCounts) {
      await trailer.WriteAsync(", assertion counts unavailable");
    }
    if (statistics.InconclusiveCount != 0) {
      await trailer.WriteAsync($", {statistics.InconclusiveCount} inconclusive{Util.Plural(statistics.InconclusiveCount)}");
    }

    if (statistics.TimeoutCount != 0) {
      await trailer.WriteAsync($", {statistics.TimeoutCount} time out{Util.Plural(statistics.TimeoutCount)}");
    }

    if (statistics.OutOfMemoryCount != 0) {
      await trailer.WriteAsync($", {statistics.OutOfMemoryCount} out of memory");
    }

    if (statistics.OutOfResourceCount != 0) {
      await trailer.WriteAsync($", {statistics.OutOfResourceCount} out of resource");
    }

    if (statistics.SolverExceptionCount != 0) {
      await trailer.WriteAsync($", {statistics.SolverExceptionCount} solver exceptions");
    }

    await trailer.WriteLineAsync();
    if (cliCompilation.TrustedPremisesSummary is { } premises) {
      await trailer.WriteLineAsync(premises);
    }
  }

  public static void ReportVerificationDiagnostics(CliCompilation compilation, IObservable<CanVerifyResult> verificationResults) {
    verificationResults.Subscribe(result => {
      // We use an intermediate reporter so we can sort the diagnostics from all parts by token
      var batchReporter = new BatchErrorReporter(compilation.Options);
      foreach (var completed in result.WorkResults) {
        completed.ReportDiagnostics(compilation.Options, result.CanVerify.FullDafnyName, batchReporter);
      }

      foreach (var diagnostic in batchReporter.AllMessages.Order()) {
        compilation.Compilation.Reporter.MessageCore(diagnostic);
      }
    });

  }

  public static async Task LogVerificationResults(CliCompilation cliCompilation, ResolutionResult resolution,
    IObservable<CanVerifyResult> verificationResults) {
    if (B3Options.Selected(cliCompilation.Options)) {
      await LogB3VerificationResults(cliCompilation, verificationResults);
      return;
    }
    VerificationResultLogger? verificationResultLogger = null;
    var proofDependencyManager = resolution.ResolvedProgram.ProofDependencyManager;
    try {
      verificationResultLogger = new VerificationResultLogger(cliCompilation.Options, proofDependencyManager);
    } catch (ArgumentException e) {
      cliCompilation.Compilation.Reporter.Error(MessageSource.Verifier, cliCompilation.Compilation.Project.StartingToken, e.Message);
    }

    verificationResults.Subscribe(result => {
      if (result.WorkResults.Any(part => part.Task.Payload is not BoogieVerificationTask)) {
        return;
      }
      // A later module may be being translated meanwhile (--verification-module-window).
      lock ((result.ProofDependencies ?? proofDependencyManager).SyncRoot) {
        verificationResultLogger?.Report(result);
      }
    },
      e => { },
      () => {
      });
    await verificationResults.WaitForComplete();
    if (verificationResultLogger != null) {
      await verificationResultLogger.Finish();
    }
  }

  private static async Task LogB3VerificationResults(CliCompilation compilation,
    IObservable<CanVerifyResult> verificationResults) {
    if (compilation.Options.Get(CommonOptionBag.VerificationLogFormat).Count == 0) {
      return;
    }
    try {
      var logger = new B3VerificationLogger(compilation.Options);
      using var subscription = verificationResults.Subscribe(result => {
        foreach (var work in result.WorkResults) {
          logger.Report(work);
        }
      }, _ => { });
      await verificationResults.WaitForComplete();
      await logger.Finish();
    } catch (Exception error) when (error is ArgumentException or IOException or UnauthorizedAccessException) {
      compilation.Compilation.Reporter.Error(MessageSource.Verifier, compilation.Compilation.Project.StartingToken,
        error.Message);
    }
  }

  public static async Task ReportProofDependencies(
    CliCompilation cliCompilation,
    ResolutionResult resolution,
    IObservable<CanVerifyResult> verificationResults) {
    var usedDependencies = new HashSet<TrackedNodeComponent>();
    Dictionary<ProofDependencyManager, HashSet<TrackedNodeComponent>>? batchDependencies = null;
    var proofDependencyManager = resolution.ResolvedProgram.ProofDependencyManager;
    var coverageReportDir = cliCompilation.Options.Get(CommonOptionBag.VerificationCoverageReport);

    verificationResults.Subscribe(result => {
      // Proof dependencies come from native evidence; other backends report none (the B3 backend
      // rejects the options that would need them).
      if (result.WorkResults.Any(part => part.Task.Payload is not BoogieVerificationTask)) {
        return;
      }
      var manager = result.ProofDependencies ?? proofDependencyManager;
      // A later module may be being translated meanwhile (--verification-module-window).
      lock (manager.SyncRoot) {
        ProofDependencyWarnings.ReportSuspiciousDependencies(cliCompilation.Options, result.Results,
          resolution.ResolvedProgram.Reporter, manager);
      }

      if (coverageReportDir == null) {
        // Only the coverage report reads the dependencies used.  Keeping a batch request's
        // manager here would keep its proof dependencies, and the program nodes they name,
        // alive until the batch ends (issue 241, F4).
        return;
      }
      var usedForResult = usedDependencies;
      if (result.ProofDependencies != null) {
        batchDependencies ??= new();
        if (!batchDependencies.TryGetValue(manager, out usedForResult)) {
          usedForResult = new HashSet<TrackedNodeComponent>();
          batchDependencies.Add(manager, usedForResult);
        }
      }
      foreach (var used in result.Results.SelectMany(part => part.Result.CoveredElements)) {
        usedForResult.Add(used);
      }
    }, e => { }, () => { });
    await verificationResults.WaitForComplete();
    if (coverageReportDir != null) {
      var reporter = new CoverageReporter(cliCompilation.Options);
      if (batchDependencies is { Count: > 0 }) {
        await reporter.SerializeBatchVerificationCoverageReport(resolution.ResolvedProgram,
          batchDependencies.Select(pair => (pair.Key, (IEnumerable<TrackedNodeComponent>)pair.Value)), coverageReportDir);
      } else {
        await reporter.SerializeVerificationCoverageReport(proofDependencyManager, resolution.ResolvedProgram,
          usedDependencies, coverageReportDir);
      }
    }
  }
}
