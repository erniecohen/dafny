#nullable enable
using System;
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using System.Reactive.Subjects;
using System.Threading;
using System.Threading.Tasks;
using DafnyB3;
using DafnyCore;
using Microsoft.Dafny;
using VCGeneration;
using Bpl = Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>The opt-in selection of the experimental B3 backend for <c>dafny verify</c>.</summary>
public static class B3Options {
  public static readonly Option<string> VerificationBackend = new("--verification-backend", () => "boogie",
    "Experimental. The backend that proves the translated program: boogie (the default), or b3, which lowers " +
    "a small fragment of the shared Boogie translation to B3 and proves it with the B3 worker named by " +
    "--b3-worker. With b3, anything outside that fragment is reported as unsupported, never as verified.") {
    ArgumentHelpName = "backend"
  };

  public static readonly Option<FileInfo?> Worker = new("--b3-worker",
    "Experimental. With --verification-backend b3, the B3 worker to run: DafnyB3.Worker.dll, or its executable.") {
    ArgumentHelpName = "path"
  };

  public static readonly Option<FileInfo?> Solver = new("--b3-solver",
    "Experimental. With --verification-backend b3, the solver the B3 worker runs. " +
    "Default: the solver Dafny would use (--solver-path, or the z3 next to Dafny, or the PATH).") {
    ArgumentHelpName = "path"
  };

  static B3Options() {
    VerificationBackend.FromAmong("boogie", "b3");
    OptionRegistry.RegisterOption(VerificationBackend, OptionScope.Cli);
    OptionRegistry.RegisterOption(Worker, OptionScope.Cli);
    OptionRegistry.RegisterOption(Solver, OptionScope.Cli);
  }

  public static IEnumerable<Option> All => [VerificationBackend, Worker, Solver];

  public static bool Selected(DafnyOptions options) => options.Get(VerificationBackend) == "b3";

  /// <summary>Options this backend cannot honor yet, because they need native Boogie evidence.</summary>
  public static string? Conflict(DafnyOptions options) {
    if (!Selected(options)) {
      return options.Get(Worker) != null || options.Get(Solver) != null
        ? "--b3-worker and --b3-solver require --verification-backend b3" : null;
    }
    if (options.Get(Worker) is not { Exists: true }) {
      return "--verification-backend b3 requires --b3-worker, the path of an existing B3 worker";
    }
    if (B3Configuration.SolverPath(options) == null) {
      return "--verification-backend b3 found no solver: give --b3-solver or --solver-path";
    }
    var unsupported = new (bool Set, string Name)[] {
      (options.Get(CommonOptionBag.PersistentTranslation), "--persistent-translation"),
      (options.Get(CommonOptionBag.PersistentIdeReports), "--persistent-ide-reports"),
      (options.Get(CommonOptionBag.PersistentCounterexamples), "--persistent-counterexamples"),
      (options.Get(CommonOptionBag.VerificationCoverageReport) != null, "--verification-coverage-report"),
      (!string.IsNullOrEmpty(options.Get(CommonOptionBag.VerificationCache)), "--verification-cache"),
      (options.Get(CommonOptionBag.TranslationWorkers) > 1, "--translation-workers"),
      (options.VerifySnapshots > 0, "--verify-snapshots"),
      (options.Get(BoogieOptionBag.VerificationErrorLimit) == 0, "--error-limit 0"),
      (options.ExtractCounterexample, "--extract-counterexample"),
      // Its positions select native splits (an assertion under {:isolate_assertions}); B3 work is per
      // implementation, so a selection by position could silently select nothing.
      (options.Get(VerifyCommand.FilterPosition) != null, "--filter-position"),
      (options.Get(CommonOptionBag.VerificationLogFormat).Any(), "--log-format"),
      (options.Get(CommonOptionBag.WarnContradictoryAssumptions), "--warn-contradictory-assumptions"),
      (options.Get(CommonOptionBag.WarnRedundantAssumptions), "--warn-redundant-assumptions"),
      (options.Get(CommonOptionBag.SuggestProofRefactoring), "--suggest-proof-refactoring"),
      (options.Get(CommonOptionBag.AnalyzeProofs), "--analyze-proofs"),
    };
    var conflicting = unsupported.Where(u => u.Set).Select(u => u.Name).ToList();
    return conflicting.Count == 0 ? null
      : $"--verification-backend b3 cannot be combined with {string.Join(", ", conflicting)}";
  }
}

/// <summary>How to run the worker, fixed for a run.</summary>
public sealed record B3Configuration(WorkerCommand Worker, int GoalDeadlineSeconds, long? ResourceLimit) {
  public static string? SolverPath(DafnyOptions options) =>
    options.Get(B3Options.Solver) is { } solver ? (solver.Exists ? solver.FullName : null)
      : ModularTerminationRecords.SolverPath(options) is { } path ? Path.GetFullPath(path) : null;

  public static B3Configuration For(DafnyOptions options) {
    var worker = options.Get(B3Options.Worker)!.FullName;
    // The worker needs a finite goal deadline of at most an hour: no --time-limit (0) means 120 seconds,
    // and a longer one is capped at an hour.
    var goalDeadline = options.TimeLimit == 0 ? 120 : (int)Math.Min(options.TimeLimit, 3600);
    long? rlimit = options.ResourceLimit > 0 ? (long)options.ResourceLimit : null;
    var arguments = new List<string>();
    string executable;
    if (worker.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)) {
      executable = DotnetHost();
      arguments.Add(worker);
    } else {
      executable = worker;
    }
    arguments.AddRange(["--protocol-v2", "--solver", SolverPath(options)!, "--goal-deadline-seconds", $"{goalDeadline}"]);
    if (rlimit is { } limit) { arguments.AddRange(["--rlimit", $"{limit}"]); }
    return new B3Configuration(new WorkerCommand(executable, arguments), goalDeadline, rlimit);
  }

  private static string DotnetHost() {
    if (Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host) { return host; }
    var process = Environment.ProcessPath;
    return process != null && Path.GetFileNameWithoutExtension(process) == "dotnet" ? process : "dotnet";
  }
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
    return new VerificationPreparationRequest(false, () => new B3VerificationBackend(options, configuration));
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
public sealed record B3ObligationResult(B3Obligation Obligation, Outcome Outcome, string? Reason);

/// <summary>Evidence of a B3 run: every obligation's outcome, or why the implementation was not lowered.</summary>
public sealed record B3VerificationResult(string Name, Bpl.IToken Token, string? Unsupported,
  IReadOnlyList<B3ObligationResult> Obligations)
  : IVerificationPayload, IVerificationOutcomeLabel, IVerificationAssertionStatistics, IVerificationDiagnosticReporting {

  public string OutcomeLabel => $"B3 {Outcome}";
  public int AssertionCount => Obligations.Count;
  public int FailedAssertionCount => Obligations.Count(o => IsFailure(o.Outcome));

  /// <summary>
  /// A counterexample, or, as in Boogie, an undecided goal that is not a timeout or a resource limit:
  /// the check might not hold. Both are reported as native failures.
  /// </summary>
  public static bool IsFailure(Outcome outcome) => outcome is DafnyB3.Outcome.Failed or DafnyB3.Outcome.Unknown;

  /// <summary>Verified exactly when the implementation was lowered and every obligation was proved.</summary>
  public VerificationOutcome Outcome {
    get {
      if (Unsupported != null) { return VerificationOutcome.Unsupported; }
      if (Obligations.Any(o => IsFailure(o.Outcome))) { return VerificationOutcome.Failed; }
      if (Obligations.FirstOrDefault(o => o.Outcome != DafnyB3.Outcome.Proved) is { } first) {
        return first.Outcome switch {
          DafnyB3.Outcome.Timeout => VerificationOutcome.Timeout,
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
/// run's one terminal result is published after the last answer. Every run starts afresh.
/// </summary>
public sealed class B3VerificationWork(DafnyOptions options, B3Configuration configuration,
  Bpl.Program program, Bpl.Implementation implementation) : IVerificationWork {
  private CancellationTokenSource? running;

  public VerificationSource Source =>
    BoogieVerificationWork.SourceOf(implementation.VerboseName, 0, implementation.tok, implementation.tok);
  public VerificationWorkStatus CacheStatus => new VerificationWorkStale();
  public bool IsIdle => Volatile.Read(ref running) == null;
  public IVerificationWork FromSeed(int seed) => new B3VerificationWork(options, configuration, program, implementation);

  public IObservable<VerificationWorkStatus>? TryRun() {
    var cancellation = new CancellationTokenSource();
    if (Interlocked.CompareExchange(ref running, cancellation, null) != null) {
      cancellation.Dispose();
      return null;
    }
    var statuses = new ReplaySubject<VerificationWorkStatus>();
    statuses.OnNext(new VerificationWorkRunning());
    _ = Task.Run(async () => {
      try {
        var result = await RunAsync(cancellation.Token);
        statuses.OnNext(new VerificationWorkCompleted(new VerificationWorkResult(result.Outcome, null,
          new VerificationMetrics(), result)));
        statuses.OnCompleted();
      } catch (OperationCanceledException) when (cancellation.IsCancellationRequested) {
        statuses.OnError(new VerificationWorkCancelledException());
      } catch (Exception error) {
        statuses.OnError(error);
      } finally {
        Interlocked.Exchange(ref running, null);
        cancellation.Dispose();
      }
    });
    return statuses;
  }

  public void Cancel() {
    try { Volatile.Read(ref running)?.Cancel(); } catch (ObjectDisposedException) { }
  }

  public async Task<B3VerificationResult> RunAsync(CancellationToken cancellationToken) {
    var lowering = new B3Lowering(program, implementation, options.ExpandLambdas && !options.FreeVarLambdaLifting,
      NonstandardLoops(options), options.Prune, options.PruneInfeasibleEdges);
    var name = implementation.VerboseName;
    if (lowering.Unsupported != null) {
      return new B3VerificationResult(name, implementation.tok, lowering.Unsupported, []);
    }
    var results = new List<B3ObligationResult>();
    foreach (var obligation in lowering.Obligations) {
      cancellationToken.ThrowIfCancellationRequested();
      var (text, unsupported, _) = lowering.Lower(obligation.Index);
      if (text == null) {
        results.Add(new B3ObligationResult(obligation, Outcome.Unsupported, unsupported));
        continue;
      }
      results.Add(await ProveAsync(obligation, text, cancellationToken));
    }
    return new B3VerificationResult(name, implementation.tok, null, results);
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

  private async Task<B3ObligationResult> ProveAsync(B3Obligation obligation, string text, CancellationToken cancellationToken) {
    var request = new Request(Protocol.SourceVersion, Guid.NewGuid().ToString("N"), B3Lowering.UnitName,
      [B3Lowering.UnitName], text);
    // A program too large for one frame is never truncated or split: the obligation is not proved.
    if (Protocol.FrameBytes(request) is var bytes && bytes > Protocol.MaxFrameBytes) {
      return new B3ObligationResult(obligation, Outcome.Unsupported,
        $"its B3 program needs a request of {bytes} bytes, over the worker's limit of {Protocol.MaxFrameBytes}");
    }
    var deadline = TimeSpan.FromSeconds(Math.Min(3600, 10 * configuration.GoalDeadlineSeconds + 60));
    try {
      var report = await WorkerClient.VerifyAsync(configuration.Worker, request, deadline, cancellationToken);
      var outcome = report.Outcomes[B3Lowering.UnitName];
      return new B3ObligationResult(obligation, outcome,
        outcome is Outcome.Proved or Outcome.Failed ? null : FirstLine(report.Receipt.StandardError));
    } catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested) {
      throw;
    } catch (Exception error) when (error is ProtocolException or IOException or InvalidOperationException
                                      or System.ComponentModel.Win32Exception or OperationCanceledException) {
      return new B3ObligationResult(obligation, Outcome.ToolError, $"the worker failed: {error.Message}");
    }
  }

  private static string? FirstLine(string text) =>
    text.Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries).FirstOrDefault();
}
