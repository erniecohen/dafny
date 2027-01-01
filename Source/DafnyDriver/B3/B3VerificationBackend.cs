#nullable enable
using System;
using System.Collections.Generic;
using System.CommandLine;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Reactive.Subjects;
using System.Threading;
using System.Threading.Tasks;
using DafnyB3;
using DafnyCore;
using Microsoft.Dafny;
using Microsoft.Dafny.LanguageServer;
using VCGeneration;
using Bpl = Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>The opt-in selection of the experimental B3 backend for the commands that verify.</summary>
public static class B3Options {
  // The options are defined in DafnyCore, so that the language server reads them from its options and project files.
  public static readonly Option<string> VerificationBackend = VerificationBackendOptions.VerificationBackend;
  public static readonly Option<FileInfo?> Worker = VerificationBackendOptions.Worker;
  public static readonly Option<FileInfo?> Solver = VerificationBackendOptions.Solver;

  public static IEnumerable<Option> All => VerificationBackendOptions.All;

  public static bool Selected(DafnyOptions options) => options.Get(VerificationBackend) == "b3";

  /// <summary>The commands whose verification runs on the selected backend: verify, the commands that verify
  /// before they compile (build, run, test and each translate target), and the language server.</summary>
  internal static bool VerifiesWithSelectedBackend(Command command) =>
    command.Name is "verify" or "build" or "run" or "test" or "server" || IsTranslateTarget(command);

  /// <summary>
  /// The commands that take a project file and never verify its program, so that its backend does not matter to them.
  /// The project dependencies that doc, extract and format build do have to be verified; <see cref="B3Dependencies"/>
  /// refuses there one that selects B3.
  /// </summary>
  internal static bool NeverVerifies(Command command) =>
    command.Name is "audit" or "doc" or "extract" or "format" or "merge-coverage-reports" or "resolve" ||
    CacheCommand.IsCacheCommand(command);

  /// <summary>
  /// Why a command without a backend option refuses a project that selects B3, or null. A command that is not known
  /// never to verify is refused: it could otherwise verify the project natively.
  /// </summary>
  internal static string? ProjectSelectionConflict(Command command) =>
    NeverVerifies(command) ? null : $"dafny {command.Name} does not support --verification-backend b3";

  internal static bool IsTranslateTarget(Command command) =>
    command.Parents.OfType<Command>().Any(parent => parent.Name == "translate");

  private static string CommandName(Command command) =>
    IsTranslateTarget(command) ? $"translate {command.Name}" : command.Name;

  /// <summary>
  /// The options rejected with B3 on every command that selects a backend, when requested with a value other than off or
  /// empty: they configure or report native verification only. docs/dev/b3/options.md lists them as "Rejected with B3".
  /// </summary>
  public static IReadOnlyList<Option> NativeOnly => [
    BoogieOptionBag.BoogieArguments, BoogieOptionBag.SolverOption, BoogieOptionBag.SolverPlugin,
    BoogieOptionBag.SolverOptionHelp, BoogieOptionBag.LegacyAllowUnsoundBvSolver,
    BoogieOptionBag.IsolateAssertions, BoogieOptionBag.VerificationErrorLimit, BoogieOptionBag.SolverLog,
    BoogieOptionBag.LegacyBoogieLibraryCheck, DeveloperOptionBag.BoogiePrint,
    DeveloperOptionBag.SplitPrint, DeveloperOptionBag.PassivePrint,
    CommonOptionBag.ExtractCounterexample, CommonOptionBag.VerificationCoverageReport,
    CommonOptionBag.NoTimeStampForCoverageReport,
    CommonOptionBag.WarnContradictoryAssumptions, CommonOptionBag.WarnRedundantAssumptions,
    CommonOptionBag.SuggestProofRefactoring, CommonOptionBag.AnalyzeProofs,
    CommonOptionBag.VerificationCache, CommonOptionBag.VerificationCacheSolverDigest,
    CommonOptionBag.CachePartition, CommonOptionBag.CachePartitionBudget, CommonOptionBag.CacheSizeCap,
    CommonOptionBag.CacheOrphanDays, CommonOptionBag.ResolutionCache, CommonOptionBag.ResolutionCacheCheck,
    CommonOptionBag.EmitUncompilableCode, CommonOptionBag.PersistentTranslation, CommonOptionBag.PersistentIdeReports,
    CommonOptionBag.PersistentCounterexamples, CommonOptionBag.PersistentTranslationAudit,
    CommonOptionBag.ReleaseCacheRecordings, CommonOptionBag.TranslationCache,
    CommonOptionBag.TranslationGlobalInputs, CommonOptionBag.OptimizeTranslationCopy,
    CommonOptionBag.TranslationWorkers, CommonOptionBag.TranslationWorkersStress,
    CommonOptionBag.ReadyModuleVerification, VerifyCommand.FilterPosition, VerifyCommand.FilterPositionBatch,
    VerifyCommand.PerformanceStatisticsOption
  ];

  /// <summary>Whether a value of a native-only option is other than off or empty.</summary>
  private static bool IsRequest(object? value) => value switch {
    null or false => false,
    System.Collections.IEnumerable sequence when sequence is not string => sequence.Cast<object>().Any(),
    _ => true
  };

  // Check effective options before binding them. Some native bindings parse flags, open files or load plugins.
  internal static string? CapabilityConflict(DafnyOptions options, Command command, Func<Option, bool> requested) {
    if (!Selected(options)) {
      return options.Get(Worker) != null || options.Get(Solver) != null
        ? "--b3-worker and --b3-solver require --verification-backend b3" : null;
    }
    if (!VerifiesWithSelectedBackend(command)) {
      return $"dafny {command.Name} does not support --verification-backend b3";
    }
    var commandName = CommandName(command);
    if (options.DafnyProject is { } project) {
      // The invoked command ignores an option of another command, as natively. The exceptions are an option of no
      // command, and one that asks for something only native verification has.
      var commandOptions = command.Options.Select(option => option.Name).ToHashSet();
      var unavailable = project.Options.Keys.Where(name => !commandOptions.Contains(name)).Order().ToList();
      var known = DafnyNewCli.AllOptions.Select(option => option.Name).ToHashSet();
      var unknown = unavailable.Where(name => !known.Contains(name)).ToList();
      if (unknown.Count != 0) {
        return $"--verification-backend b3 cannot use unknown project options: {string.Join(", ", unknown)}";
      }
      // A value that does not parse counts as a request.
      var native = unavailable.Where(name => NativeOnly.Any(option => option.Name == name &&
        (!project.TryGetValue(option, out var value) || IsRequest(value))) ||
        name == LanguageServer.VerifySnapshots.Name &&
        (!project.TryGetValue(LanguageServer.VerifySnapshots, out var level) || level is not 0u)).ToList();
      if (native.Count != 0) {
        return $"--verification-backend b3 cannot use project options that only native verification supports: {string.Join(", ", native)}";
      }
    }

    var unsupported = NativeOnly.Where(option =>
        command.Options.Contains(option) && requested(option) && IsRequest(options.Get(option)))
      .Select(option => $"--{option.Name}").ToList();
    if (unsupported.Count != 0) {
      return $"--verification-backend b3 cannot be combined with {string.Join(", ", unsupported)}";
    }
    if (options.Get(CommonOptionBag.ProgressOption) == CommonOptionBag.ProgressLevel.Batch) {
      return "--verification-backend b3 cannot be combined with --progress Batch, which reports native assertion batches";
    }
    if (command.Name != "verify" && requested(CommonOptionBag.ProgressOption) &&
        options.Get(CommonOptionBag.ProgressOption) != CommonOptionBag.ProgressLevel.None) {
      return $"--verification-backend b3 cannot be combined with --progress on dafny {commandName}, which reports no verification progress";
    }
    if (command.Name == "server" && requested(CommonOptionBag.VerificationLogFormat) &&
        options.Get(CommonOptionBag.VerificationLogFormat).Count != 0) {
      // The language server accepts the option of dafny verify, but writes no verification log.
      return "--verification-backend b3 cannot be combined with --log-format on dafny server, which writes no verification logs";
    }
    if (options.Get(BoogieOptionBag.VerificationTimeLimit) is 0 or > B3Configuration.MaxTimeLimitSeconds) {
      return "--verification-backend b3 requires --verification-time-limit between 1 and 600 seconds";
    }
    if (options.Get(BoogieOptionBag.Cores) > int.MaxValue) {
      return "--verification-backend b3 requires --cores to fit in a signed 32-bit integer";
    }
    if (command.Name != "server" && B3VerificationLogger.ConfigurationConflict(options) is { } logConflict) {
      return $"--verification-backend b3 cannot write the logs of --log-format: {logConflict}";
    }
    return null;
  }

  internal static string? ConfigureSolver(DafnyOptions options) {
    var requestedWorker = options.Get(Worker);
    var bundledDirectory = Path.Combine(AppContext.BaseDirectory, "b3");
    var worker = requestedWorker ?? new FileInfo(Path.Combine(bundledDirectory, "DafnyB3.Worker"));
    if (!worker.Exists) {
      return "--verification-backend b3 requires --b3-worker, the path of an existing B3 worker " +
             $"(worker not found at '{worker.FullName}')";
    }
    var path = B3Configuration.SolverPath(options);
    if (requestedWorker == null && options.Get(Solver) == null && options.Get(BoogieOptionBag.SolverPath) == null) {
      path = Path.Combine(bundledDirectory, "z3");
      if (!File.Exists(path)) {
        return $"--verification-backend b3 found no bundled solver at '{path}': give --b3-solver or --solver-path";
      }
    }
    if (path == null) {
      return "--verification-backend b3 found no solver: give --b3-solver or --solver-path";
    }
    options.Set(Worker, worker);
    // The worker and shared frontend (including library admission) must refer to the same solver.
    options.ProverOptions.RemoveAll(option => option.StartsWith("PROVER_PATH=", StringComparison.Ordinal));
    options.ProverOptions.Add($"PROVER_PATH={path}");
    return null;
  }
}

/// <summary>How to run the worker, fixed for a run.</summary>
public sealed record B3Configuration(WorkerCommand Worker) {
  /// <summary>The longest wall-clock limit of an obligation. B3 always runs with one.</summary>
  public const int MaxTimeLimitSeconds = 600;

  internal SemaphoreSlim? Capacity { get; init; }

  public static string? SolverPath(DafnyOptions options) =>
    options.Get(B3Options.Solver) is { } solver ? (solver.Exists ? solver.FullName : null)
      : ModularTerminationRecords.SolverPath(options) is { } path ? Path.GetFullPath(path) : null;

  public static B3Configuration For(DafnyOptions options) {
    var worker = options.Get(B3Options.Worker)!.FullName;
    var arguments = new List<string>();
    string executable;
    if (worker.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)) {
      executable = DotnetHost();
      arguments.Add(worker);
    } else {
      executable = worker;
    }
    arguments.AddRange(["--protocol-v2", "--solver", SolverPath(options)!]);
    return new B3Configuration(new WorkerCommand(executable, arguments)) {
      Capacity = new SemaphoreSlim(options.VcsCores, options.VcsCores)
    };
  }

  // The translator attaches the effective settings to each implementation, including module overrides.
  internal WorkerCommand ForImplementation(Bpl.Implementation implementation, B3Limits limits) {
    var arguments = new List<string>(Worker.Arguments) {
      "--goal-deadline-seconds", $"{limits.TimeLimitSeconds}", "--solver-arg", "-in"
    };
    if (limits.ResourceLimit != 0) { arguments.AddRange(["--rlimit", $"{limits.ResourceLimit}"]); }
    for (var attribute = implementation.Attributes; attribute != null; attribute = attribute.Next) {
      if (attribute.Key != "smt_option" || attribute.Params.Count != 2 ||
          attribute.Params[0] is not string name || attribute.Params[1] is not string value) {
        continue;
      }
      if ((name, value) is ("smt.arith.nl", "false") or
          ("smt.arith.solver", "0" or "1" or "2" or "3" or "4" or "5" or "6") or
          (DafnyOptions.RefineInjAxiomsOption, "false")) {
        arguments.AddRange(["--solver-arg", $"{name}={value}"]);
      }
    }
    return Worker with { Arguments = arguments };
  }

  private static string DotnetHost() {
    if (Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host) { return host; }
    var process = Environment.ProcessPath;
    return process != null && Path.GetFileNameWithoutExtension(process) == "dotnet" ? process : "dotnet";
  }
}

/// <summary>
/// The limits of each obligation of an implementation: a wall-clock limit, and a limit in the solver's resource units,
/// where 0 is none.
/// </summary>
internal readonly record struct B3Limits(uint TimeLimitSeconds, uint ResourceLimit) {
  /// <summary>
  /// The limits the native backend applies. Boogie itself reads them, so an attribute of the declaration wins over the
  /// option, whichever is larger. The translation has already turned Dafny's units into Boogie's: <c>{:rlimit N}</c> is
  /// N thousand resource units, and <c>{:resource_limit N}</c> is N.
  /// </summary>
  public static B3Limits For(DafnyOptions options, Bpl.Implementation implementation) =>
    new(implementation.GetTimeLimit(options), implementation.GetResourceLimit(options));

  /// <summary>
  /// Why B3 cannot apply the limits, or null. The options pass the gate, so only an attribute can be out of range.
  /// </summary>
  public string? Unsupported => TimeLimitSeconds is >= 1 and <= B3Configuration.MaxTimeLimitSeconds ? null
    : $"its {{:timeLimit}} or {{:timeLimitMultiplier}} gives a time limit of {TimeLimitSeconds} seconds, and B3 " +
      $"requires one between 1 and {B3Configuration.MaxTimeLimitSeconds} seconds";
}

/// <summary>
/// The experimental B3 backend at the P1 seam. It takes the shared pre-VC Boogie translation, selects the
/// implementations the native backend would verify, and verifies each by lowering it to B3 and running
/// the B3 worker on one program per checked site. It never creates Boogie verification tasks, VCs or
/// provers. Only a run whose every obligation the worker proved is verified.
/// </summary>
public sealed class B3VerificationBackend(DafnyOptions options, B3Configuration configuration)
  : IVerificationBackend<Bpl.Program> {

  public static VerificationPreparationRequest CreateRequest(DafnyOptions options) {
    var configuration = B3Configuration.For(options);
    return new VerificationPreparationRequest(false, () => new B3VerificationBackend(options, configuration),
      Backend: VerificationBackendOptions.B3);
  }

  public Task<VerificationPreparation> PrepareAsync(Bpl.Program input, CancellationToken cancellationToken) {
    var errors = new List<string>();
    var sink = new ErrorSink(errors);
    if (input.Resolve(options, sink) != 0 || input.Typecheck(options, sink) != 0) {
      return Task.FromResult(VerificationPreparation.Failed(VerificationOutcome.ToolError,
        new ArgumentException("The Boogie program is not well formed:\n" + string.Join("\n", errors))));
    }
    var selected = SelectedImplementations(options, input);
    return Task.FromResult(VerificationPreparation.Ready(
      selected.Select(implementation => new B3VerificationWork(options, configuration, input, implementation))));
  }

  /// <summary>The implementations the native backend selects, in program order.</summary>
  public static IReadOnlyList<Bpl.Implementation> SelectedImplementations(DafnyOptions options, Bpl.Program program) =>
    program.Implementations.Where(implementation => ((Bpl.ExecutionEngineOptions)options).UserWantsToCheckRoutine(implementation.VerboseName) &&
                                                    !implementation.IsSkipVerification(options)).ToList();

  private sealed class ErrorSink(List<string> errors) : Bpl.IErrorSink {
    public void Error(Bpl.IToken tok, string msg) => errors.Add($"{tok.filename}({tok.line},{tok.col}): {msg}");
  }
}

/// <summary>The account of one obligation.</summary>
public sealed record B3ObligationResult(B3Obligation Obligation, Outcome Outcome, string? Reason,
  long? ResourceCount = null);

/// <summary>Evidence of a B3 run: every obligation's outcome, or why the implementation was not lowered.</summary>
public sealed record B3VerificationResult(string Name, Bpl.IToken Token, string? Unsupported,
  IReadOnlyList<B3ObligationResult> Obligations)
  : IVerificationPayload, IVerificationOutcomeLabel, IVerificationAssertionStatistics, IVerificationDiagnosticReporting {

  public DateTimeOffset StartTime { get; init; }
  public string OutcomeLabel => $"B3 {Outcome}";
  public int AssertionCount => Obligations.Count;
  public int FailedAssertionCount => Obligations.Count(o => IsFailure(o.Outcome));

  public static bool IsFailure(Outcome outcome) => outcome is DafnyB3.Outcome.Failed or DafnyB3.Outcome.Unknown;

  public long? ResourceCount {
    get {
      if (Obligations.Count == 0 || Obligations.Any(o => o.ResourceCount == null)) { return null; }
      var total = Obligations.Sum(o => (decimal)o.ResourceCount!.Value);
      return total <= long.MaxValue ? (long)total : null;
    }
  }

  /// <summary>The CLI's native-compatible failure accounting also counts unknown assertions as failures.</summary>
  public VerificationOutcome Outcome => Obligations.Any(o => IsFailure(o.Outcome))
    ? VerificationOutcome.Failed : StructuredOutcome;

  /// <summary>The solver's more specific outcome for structured results.</summary>
  public VerificationOutcome StructuredOutcome {
    get {
      if (Unsupported != null) { return VerificationOutcome.Unsupported; }
      if (Obligations.Any(o => o.Outcome == DafnyB3.Outcome.Failed)) { return VerificationOutcome.Failed; }
      if (Obligations.FirstOrDefault(o => o.Outcome != DafnyB3.Outcome.Proved) is { } first) {
        return first.Outcome switch {
          DafnyB3.Outcome.Timeout => VerificationOutcome.Timeout,
          DafnyB3.Outcome.Unknown => VerificationOutcome.Inconclusive,
          DafnyB3.Outcome.ResourceLimit => VerificationOutcome.ResourceExhaustion,
          DafnyB3.Outcome.Unsupported => VerificationOutcome.Unsupported,
          DafnyB3.Outcome.Cancelled => VerificationOutcome.Cancelled,
          _ => VerificationOutcome.ToolError
        };
      }
      return VerificationOutcome.Verified;
    }
  }

  public void ReportDiagnostics(IVerificationWork work, DafnyOptions options, string name, ErrorReporter reporter) {
    if (Unsupported != null) {
      reporter.Error(MessageSource.Verifier, BoogieGenerator.ToDafnyToken(Token),
        $"The B3 backend does not support {Name}: {Unsupported}");
      return;
    }
    foreach (var obligation in Obligations) {
      if (IsFailure(obligation.Outcome)) {
        reporter.ReportBoogieError(Describe(obligation.Obligation, options));
      } else if (obligation.Outcome != DafnyB3.Outcome.Proved) {
        var what = obligation.Obligation.Kind switch {
          B3ObligationKind.Precondition => "precondition", B3ObligationKind.Postcondition => "postcondition",
          B3ObligationKind.InvariantEntry or B3ObligationKind.InvariantMaintained => "invariant",
          _ => "assertion"
        };
        var reason = obligation.Reason == null ? "" : $": {obligation.Reason}";
        reporter.Error(MessageSource.Verifier, BoogieGenerator.ToDafnyToken(obligation.Obligation.Token),
          $"The B3 backend did not prove this {what} ({obligation.Outcome}{reason})");
      }
    }
  }

  /// <summary>The native report of a failed check, as <c>Counterexample.CreateErrorInformation</c> makes it.</summary>
  public static ErrorInformation Describe(B3Obligation obligation, DafnyOptions options) {
    ErrorInformation information;
    Bpl.ProofObligationDescription description;
    switch (obligation) {
      case { Kind: B3ObligationKind.Precondition, Site: Bpl.CallCmd call, Clause: Bpl.Requires requires }:
        description = call.Description;
        if (requires.ErrorMessage != null && !options.ForceBplErrors) {
          return ErrorInformation.Create(call.tok, requires.ErrorMessage);
        }
        information = ErrorInformation.Create(call.tok, call.Description.FailureDescription, "Error");
        information.Kind = ErrorKind.Precondition;
        information.AddAuxInfo(requires.tok, requires.Description.FailureDescription, "Related location");
        break;
      case { Kind: B3ObligationKind.Postcondition, Site: Bpl.ReturnCmd returnCmd, Clause: Bpl.Ensures ensures }:
        description = returnCmd.Description;
        if (ensures.ErrorMessage != null && !options.ForceBplErrors) {
          return ErrorInformation.Create(returnCmd.tok, ensures.ErrorMessage);
        }
        information = ErrorInformation.Create(returnCmd.tok, returnCmd.Description.FailureDescription, "Error");
        information.Kind = ErrorKind.Postcondition;
        information.AddAuxInfo(ensures.tok, ensures.Description.FailureDescription, "Related location");
        break;
      case { Kind: B3ObligationKind.InvariantEntry or B3ObligationKind.InvariantMaintained, Site: Bpl.AssertCmd invariant }:
        // As Boogie reports the assertion it makes of an invariant when it cuts the loop: its own description, the
        // invariant's as a related message unless that is a plain assertion's, and never the invariant's custom
        // error message.
        Bpl.AssertCmd failing = obligation.Kind == B3ObligationKind.InvariantEntry
          ? new Bpl.LoopInitAssertCmd(invariant.tok, invariant.Expr, invariant)
          : new Bpl.LoopInvMaintainedAssertCmd(invariant.tok, invariant.Expr, invariant);
        description = invariant.Description;
        information = ErrorInformation.Create(failing.tok, failing.Description.FailureDescription, "Error");
        information.Kind = obligation.Kind == B3ObligationKind.InvariantEntry
          ? ErrorKind.InvariantEntry : ErrorKind.InvariantMaintainance;
        if (invariant.Description is not Bpl.AssertionDescription) {
          information.AddAuxInfo(failing.tok, invariant.Description.FailureDescription, "Related message");
        }
        break;
      case { Kind: B3ObligationKind.Assertion, Site: Bpl.AssertCmd assert }:
        description = assert.Description;
        if (assert.ErrorMessage != null && !options.ForceBplErrors) {
          return ErrorInformation.Create(assert.tok, assert.ErrorMessage);
        }
        information = ErrorInformation.Create(assert.tok, assert.Description.FailureDescription, "Error");
        information.Kind = ErrorKind.Assertion;
        break;
      default:
        throw new ArgumentException($"Unexpected obligation {obligation}");
    }
    if (options.ShowProofObligationExpressions) {
      Compilation.AddAssertedExprToErrorInfo(options, description, information);
    }
    return information;
  }
}

/// <summary>
/// One selected implementation. A run lowers it and asks the worker about each obligation in turn; the
/// run's one terminal result is published after the last answer. Every run starts afresh. At most one run
/// is under way: one requested while a cancelled run is still ending is queued behind it.
/// </summary>
public sealed class B3VerificationWork(DafnyOptions options, B3Configuration configuration,
  Bpl.Program program, Bpl.Implementation implementation) : IVerificationWork {
  private sealed class Run {
    public readonly CancellationTokenSource Cancellation = new();
    // Completed once this run, and every run it was queued behind, has published its last status.
    public readonly TaskCompletionSource Ended = new(TaskCreationOptions.RunContinuationsAsynchronously);
  }

  private readonly object gate = new();
  // The last run requested, until it has ended; guarded by the gate.
  private Run? latest;

  public VerificationSource Source =>
    BoogieVerificationWork.SourceOf(implementation.VerboseName, 0, implementation.tok, implementation.tok);
  public VerificationWorkStatus CacheStatus => new VerificationWorkStale();
  public bool IsIdle { get { lock (gate) { return latest == null; } } }
  public IVerificationWork FromSeed(int seed) => new B3VerificationWork(options, configuration, program, implementation);

  public IObservable<VerificationWorkStatus>? TryRun() {
    var run = new Run();
    Run? cancelled;
    lock (gate) {
      if (latest is { Cancellation.IsCancellationRequested: false }) {
        run.Cancellation.Dispose();
        return null;
      }
      cancelled = latest;
      latest = run;
    }
    var statuses = new ReplaySubject<VerificationWorkStatus>();
    statuses.OnNext(cancelled == null ? new VerificationWorkRunning() : new VerificationWorkQueued());
    _ = Task.Run(async () => {
      try {
        if (cancelled != null) {
          await cancelled.Ended.Task.WaitAsync(run.Cancellation.Token);
          statuses.OnNext(new VerificationWorkRunning());
        }
        var startTime = DateTimeOffset.UtcNow;
        var started = Stopwatch.GetTimestamp();
        var result = (await RunAsync(run.Cancellation.Token)) with { StartTime = startTime };
        statuses.OnNext(new VerificationWorkCompleted(new VerificationWorkResult(result.Outcome, null,
          new VerificationMetrics(result.ResourceCount, Stopwatch.GetElapsedTime(started)), result)));
        statuses.OnCompleted();
      } catch (OperationCanceledException) when (run.Cancellation.IsCancellationRequested) {
        // As a cancelled native run, a cancelled run leaves its work stale, with no result.
        statuses.OnNext(new VerificationWorkStale());
        statuses.OnError(new VerificationWorkCancelledException());
      } catch (Exception error) {
        statuses.OnError(error);
      } finally {
        // A run cancelled while it was queued reports that at once, but ends only after the run before it.
        if (cancelled != null) { await cancelled.Ended.Task; }
        lock (gate) {
          if (latest == run) { latest = null; }
        }
        run.Ended.SetResult();
        run.Cancellation.Dispose();
      }
    });
    return statuses;
  }

  public void Cancel() {
    Run? run;
    lock (gate) { run = latest; }
    try { run?.Cancellation.Cancel(); } catch (ObjectDisposedException) { }
  }

  // The lowering recurses over the nesting of Boogie expressions, and gives up on an expression nested too
  // deeply for the stack it has. On its own stack of this size, how deep it can go does not depend on the
  // thread that runs the work: a long string literal is nested one level per character.
  public const int LoweringStackBytes = 256 << 20;

  public async Task<B3VerificationResult> RunAsync(CancellationToken cancellationToken) {
    var name = implementation.VerboseName;
    var limits = B3Limits.For(options, implementation);
    if (limits.Unsupported is { } unsupportedLimit) {
      return new B3VerificationResult(name, implementation.tok, unsupportedLimit, []);
    }
    var lowering = await DeepStack.RunAsync(() => new B3Lowering(program, implementation,
      options.ExpandLambdas && !options.FreeVarLambdaLifting,
      NonstandardLoops(options), options.Prune, options.PruneInfeasibleEdges,
      options.Get(VerificationBackendOptions.LegacyB3AxiomSelection),
      new B3Splitting(options.VcsSplitOnEveryAssert, options.VcsMaxSplits, options.VcsMaxKeepGoingSplits,
        options.RemoveEmptyBlocks),
      options.Get(VerificationBackendOptions.LegacyB3CheckVisibility),
      options.Get(VerificationBackendOptions.B3JoinThreshold)), LoweringStackBytes, cancellationToken);
    if (lowering.Unsupported != null) {
      return new B3VerificationResult(name, implementation.tok, lowering.Unsupported, []);
    }
    // Hold a slot until the worker is disposed, including between obligations while it is idle.
    if (configuration.Capacity is { } capacity) {
      await capacity.WaitAsync(cancellationToken);
    }
    try {
      var worker = configuration.ForImplementation(implementation, limits);
      var deadline = WorkerClient.GoalProgressDeadline(TimeSpan.FromSeconds(limits.TimeLimitSeconds));
      await using var client = new WorkerClient(worker,
        reuse: Environment.GetEnvironmentVariable("DAFNY_B3_DISABLE_WORKER_REUSE") != "1");
      var results = new List<B3ObligationResult>();
      foreach (var obligation in lowering.Obligations) {
        cancellationToken.ThrowIfCancellationRequested();
        var lowered = await DeepStack.RunAsync(() => lowering.Lower(obligation.Index), LoweringStackBytes,
          cancellationToken);
        if (lowered.Program == null) {
          results.Add(new B3ObligationResult(obligation, Outcome.Unsupported, lowered.Unsupported));
          continue;
        }
        results.Add(await ProveAsync(client, deadline, obligation, lowering, lowered, cancellationToken));
      }
      return new B3VerificationResult(name, implementation.tok, null, results);
    } finally {
      configuration.Capacity?.Release();
    }
  }

  /// <summary>
  /// Why the pinned Boogie would not cut loops in its standard way under these options, or null. The lowering
  /// follows only the standard cut (VCGeneration/Transformations/RemoveBackEdges.cs) after the default pruning.
  /// </summary>
  public static string? NonstandardLoops(DafnyOptions options) {
    var set = new (bool Set, string Name)[] {
      (options.LoopUnrollCount != -1, "/loopUnroll"),
      (options.KInductionDepth >= 0, "/kInductionDepth"),
      (options.ExtractLoops, "/extractLoops"),
      (options.AlwaysAssumeFreeLoopInvariants, "/alwaysAssumeFreeLoopInvariants"),
      (!options.PruneInfeasibleEdges, "/noPruneInfeasibleEdges"),
    }.Where(o => o.Set).Select(o => o.Name).ToList();
    return set.Count == 0 ? null : $"the B3 backend does not model {string.Join(", ", set)}";
  }

  private async Task<B3ObligationResult> ProveAsync(WorkerClient client, TimeSpan deadline, B3Obligation obligation,
    B3Lowering lowering, B3LoweredObligation lowered, CancellationToken cancellationToken) {
    var request = new Request(Protocol.SourceVersion, Guid.NewGuid().ToString("N"), B3Lowering.UnitName,
      [B3Lowering.UnitName], lowered.Program, ReportProgress: true);
    var bytes = Protocol.FrameBytes(request);
    if (bytes > Protocol.MaxFrameBytes && lowered.ReturnPaths.Count != 0) {
      // Diagnostic labels must not turn a check that fits into an unsupported one.
      lowered = await DeepStack.RunAsync(() => lowering.Lower(obligation.Index, includeReturnPaths: false),
        LoweringStackBytes, cancellationToken);
      request = request with { Source = lowered.Program };
      bytes = Protocol.FrameBytes(request);
    }
    // A program too large for one frame is never truncated or split: the obligation is not proved.
    if (bytes > Protocol.MaxFrameBytes) {
      return new B3ObligationResult(obligation, Outcome.Unsupported,
        $"its B3 program needs a request of {bytes} bytes, over the worker's limit of {Protocol.MaxFrameBytes}");
    }
    try {
      var report = await client.VerifyAsync(request, deadline, cancellationToken);
      var outcome = report.Outcomes[B3Lowering.UnitName];
      if (report.ReturnPath is int path && path >= 0 && path < lowered.ReturnPaths.Count) {
        obligation = obligation with { Site = lowered.ReturnPaths[path] };
      }
      var reason = outcome is Outcome.Proved or Outcome.Failed ? null : FirstLine(report.Receipt.StandardError);
      if (outcome == Outcome.ToolError && reason == null) {
        reason = "the worker reported a tool error without a diagnostic";
      }
      return new B3ObligationResult(obligation, outcome, reason, report.ResourceCount);
    } catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested) {
      throw;
    } catch (Exception error) when (error is IOException or InvalidOperationException
                                      or System.ComponentModel.Win32Exception or AggregateException) {
      return new B3ObligationResult(obligation, Outcome.ToolError, $"the worker failed: {error.Message}");
    }
  }

  private static string? FirstLine(string text) =>
    text.Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries).FirstOrDefault();
}
