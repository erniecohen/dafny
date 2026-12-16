using Microsoft.Boogie;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Verification;

// The existing backend CI selector includes these whole-program compatibility controls.
public class BoogieVerificationBackendTestsWholeProgram {
  [Theory]
  [InlineData(PipelineOutcome.Done, VerificationProgramStatus.Done, true)]
  [InlineData(PipelineOutcome.VerificationCompleted, VerificationProgramStatus.VerificationCompleted, true)]
  [InlineData(PipelineOutcome.ResolutionError, VerificationProgramStatus.ResolutionError, false)]
  [InlineData(PipelineOutcome.TypeCheckingError, VerificationProgramStatus.TypeCheckingError, false)]
  [InlineData(PipelineOutcome.ResolvedAndTypeChecked, VerificationProgramStatus.ResolvedAndTypeChecked, false)]
  [InlineData(PipelineOutcome.FatalError, VerificationProgramStatus.FatalError, false)]
  [InlineData((PipelineOutcome)12345, VerificationProgramStatus.FatalError, false)]
  public void StagesRetainNativeEvidence(PipelineOutcome outcome, VerificationProgramStatus status, bool completed) {
    var stats = new PipelineStatistics { VerifiedCount = 13, CachedVerifiedCount = 7, SolverExceptionCount = 2 };
    var result = BoogieProgramVerificationReporting.Wrap(outcome, stats);
    Assert.Equal(status, result.Status);
    Assert.Equal(completed, result.Completed);
    Assert.Equal(completed, result.Succeeded); // The historical predicate does not examine SolverExceptionCount.
    var native = BoogieProgramVerificationReporting.GetNative(result);
    Assert.Equal(outcome, native.Outcome);
    Assert.Same(stats, native.Statistics);
  }

  [Theory]
  [InlineData(0)]
  [InlineData(1)]
  [InlineData(2)]
  [InlineData(3)]
  [InlineData(4)]
  public void EveryLegacyFailureCounterRejectsCliSuccess(int counter) {
    var stats = new PipelineStatistics();
    switch (counter) {
      case 0: stats.ErrorCount = 1; break;
      case 1: stats.InconclusiveCount = 1; break;
      case 2: stats.TimeoutCount = 1; break;
      case 3: stats.OutOfResourceCount = 1; break;
      case 4: stats.OutOfMemoryCount = 1; break;
    }
    foreach (var outcome in new[] { PipelineOutcome.Done, PipelineOutcome.VerificationCompleted }) {
      var result = BoogieProgramVerificationReporting.Wrap(outcome, stats);
      Assert.True(result.Completed); // The old server deliberately uses only the stage.
      Assert.False(result.Succeeded);
      Assert.False(DafnyMain.IsBoogieVerified(outcome, stats));
    }
  }

  [Fact]
  public void ForeignEvidenceCannotBeProjectedAsNativeStatistics() {
    Assert.Throws<InvalidOperationException>(() => BoogieProgramVerificationReporting.GetNative(
      new(VerificationProgramStatus.VerificationCompleted, new())));
    Assert.Throws<InvalidOperationException>(() => BoogieProgramVerificationReporting.GetNative(
      new(VerificationProgramStatus.VerificationCompleted, new(), new ForeignEvidence())));
  }

  private sealed class ForeignEvidence : IVerificationPayload { }

  [Theory]
  [InlineData(VerificationProgramStatus.Done, VerificationProgramStatus.VerificationCompleted, true)]
  [InlineData(VerificationProgramStatus.VerificationCompleted, VerificationProgramStatus.Done, false)]
  [InlineData(VerificationProgramStatus.Done, VerificationProgramStatus.TypeCheckingError, false)]
  [InlineData(VerificationProgramStatus.ResolutionError, VerificationProgramStatus.Done, true)]
  [InlineData(VerificationProgramStatus.ResolutionError, VerificationProgramStatus.TypeCheckingError, true)]
  public void OrderedModuleFoldRetainsFirstFailureAndDone(VerificationProgramStatus a,
    VerificationProgramStatus b, bool keepFirst) {
    var first = new VerificationProgramResult(a, new());
    var second = new VerificationProgramResult(b, new(Errors: 1));
    Assert.Same(keepFirst ? first : second, VerificationProgramResult.Merge(first, second));
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun, true)]
  [InlineData(BoogieProgramPreparation.CliWithRerun, false)]
  [InlineData(BoogieProgramPreparation.LegacyServer, true)]
  [InlineData(BoogieProgramPreparation.LegacyServer, false)]
  public async Task NativeWholeProgramRetainsPositiveAndNegativeProofs(BoogieProgramPreparation mode, bool valid) {
    var output = new StringWriter();
    var options = Options(output);
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    IVerificationProgramBackend<BoogieProgramVerificationRequest> backend =
      new BoogieProgramVerificationBackend(options, output, engine);
    var result = await backend.VerifyAsync(new(Parse($"procedure P(); implementation P() {{ assert {valid.ToString().ToLowerInvariant()}; }}"),
      "whole-program.bpl", "whole-program", mode));
    Assert.Equal(VerificationProgramStatus.VerificationCompleted, result.Status);
    Assert.True(result.Completed);
    Assert.Equal(valid, result.Succeeded);
    var stats = BoogieProgramVerificationReporting.GetNative(result).Statistics;
    Assert.Equal(valid ? 1 : 0, stats.VerifiedCount);
    Assert.Equal(valid ? 0 : 1, stats.ErrorCount);
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun)]
  [InlineData(BoogieProgramPreparation.LegacyServer)]
  public async Task NativePreparationRetainsGraphPasses(BoogieProgramPreparation mode) {
    var options = Options(TextWriter.Null);
    options.CoalesceBlocks = true;
    options.ProcsToCheck.Add("Other");
    var program = Parse("procedure P(); implementation P() { var dead:int; entry: goto exit; exit: assert true; return; }");
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var result = await new BoogieProgramVerificationBackend(options, TextWriter.Null, engine)
      .VerifyAsync(new(program, "whole-program.bpl", "passes", mode));
    Assert.True(result.Succeeded);
    Assert.Equal(0, BoogieProgramVerificationReporting.GetNative(result).Statistics.VerifiedCount);
    var implementation = Assert.Single(program.Implementations);
    Assert.Empty(implementation.LocVars);
    Assert.Single(implementation.Blocks);
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun)]
  [InlineData(BoogieProgramPreparation.LegacyServer)]
  public async Task NativePreparationRetainsInlining(BoogieProgramPreparation mode) {
    var options = Options(TextWriter.Null);
    var program = Parse("procedure {:inline 1} Q() returns (x:int); " +
      "implementation {:inline 1} Q() returns (x:int) { x := 1; } " +
      "procedure P(); implementation P() { var x:int; call x := Q(); assert x == 1; }");
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var result = await new BoogieProgramVerificationBackend(options, TextWriter.Null, engine)
      .VerifyAsync(new(program, "whole-program.bpl", "inline", mode));
    Assert.True(result.Succeeded);
    Assert.Equal(1, BoogieProgramVerificationReporting.GetNative(result).Statistics.VerifiedCount);
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun)]
  [InlineData(BoogieProgramPreparation.LegacyServer)]
  public async Task NativePreparationRetainsModifiesInference(BoogieProgramPreparation mode) {
    var options = Options(TextWriter.Null);
    options.InferModifies = true;
    var program = Parse("var g:int; procedure P(); implementation P() { g := 1; }");
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var result = await new BoogieProgramVerificationBackend(options, TextWriter.Null, engine)
      .VerifyAsync(new(program, "whole-program.bpl", "modifies", mode));
    Assert.True(result.Succeeded);
    Assert.Equal("g", Assert.Single(Assert.Single(program.TopLevelDeclarations.OfType<Procedure>()).Modifies).Name);
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun, "missing", VerificationProgramStatus.ResolutionError)]
  [InlineData(BoogieProgramPreparation.CliWithRerun, "0", VerificationProgramStatus.TypeCheckingError)]
  [InlineData(BoogieProgramPreparation.LegacyServer, "missing", VerificationProgramStatus.ResolutionError)]
  [InlineData(BoogieProgramPreparation.LegacyServer, "0", VerificationProgramStatus.TypeCheckingError)]
  public async Task InvalidTranslationIsNotAnEmptySuccess(BoogieProgramPreparation mode, string assertion,
    VerificationProgramStatus status) {
    var output = new StringWriter();
    var options = Options(output);
    var path = Path.Combine(Path.GetTempPath(), "whole-program-" + Guid.NewGuid() + ".bpl");
    try {
      using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
      var backend = new BoogieProgramVerificationBackend(options, output, engine);
      var result = await backend.VerifyAsync(new(Parse($"procedure P(); implementation P() {{ assert {assertion}; }}"),
        path, null, mode));
      Assert.Equal(status, result.Status);
      Assert.False(result.Completed);
      Assert.False(result.Succeeded);
      Assert.Equal(mode == BoogieProgramPreparation.CliWithRerun, File.Exists(path));
      Assert.Equal(mode == BoogieProgramPreparation.CliWithRerun,
        output.ToString().Contains("re-running Boogie to get better debug information"));
    } finally {
      File.Delete(path);
    }
  }

  [Fact]
  public async Task BoogieOnceFacadeRetainsDisabledVerification() {
    var output = new StringWriter();
    var options = Options(output);
    options.Verify = false;
    options.VerifySnapshots = 2;
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var result = await DafnyMain.BoogieOnce(new ErrorReporterSink(options), options, output, engine,
      "whole-program.dfy", "M", Parse("procedure P(); implementation P() { assert false; }"), "program");
    Assert.Equal(PipelineOutcome.Done, result.Outcome);
    Assert.Equal(0, result.Statistics.VerifiedCount);
    Assert.Equal(0, result.Statistics.ErrorCount);
  }

  [Theory]
  [InlineData(true)]
  [InlineData(false)]
  public async Task BoogieOnceFacadeRetainsProofFailures(bool valid) {
    var output = new StringWriter();
    var options = Options(output);
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var result = await DafnyMain.BoogieOnce(new ErrorReporterSink(options), options, output, engine,
      "whole-program.dfy", "M", Parse($"procedure P(); implementation P() {{ assert {valid.ToString().ToLowerInvariant()}; }}"), null!);
    Assert.Equal(PipelineOutcome.VerificationCompleted, result.Outcome);
    Assert.Equal(valid ? 1 : 0, result.Statistics.VerifiedCount);
    Assert.Equal(valid ? 0 : 1, result.Statistics.ErrorCount);
  }

  [Theory]
  [InlineData(0, null, null)]
  [InlineData(1, "request", null)]
  [InlineData(2, null, "main_program_id_M")]
  [InlineData(2, "request", "request_M")]
  public void ModuleRequestRetainsSnapshotThresholdAndDefaultFilename(int snapshots, string? id, string? expectedId) {
    var options = Options(TextWriter.Null);
    options.VerifySnapshots = snapshots;
    var program = Parse("procedure P();");
    var request = BoogieProgramVerificationBackend.CreateModuleRequest(options, "input.dfy", "M", program, id);
    Assert.Same(program, request.Program);
    Assert.Equal(expectedId, request.ProgramId);
    Assert.Equal(Path.Combine(Path.GetTempPath(), "input_M.bpl"), request.BplFileName);
    Assert.Equal(BoogieProgramPreparation.CliWithRerun, request.Preparation);
    options.PrintFile = Path.Combine("output", "printed.bpl");
    request = BoogieProgramVerificationBackend.CreateModuleRequest(options, "input.dfy", "M", program, id);
    Assert.Equal(Path.Combine("output", "printed_M.bpl"), request.BplFileName);
  }

  [Fact]
  public void ServerPreparationErrorsRemainSynchronous() {
    var options = Options(TextWriter.Null);
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    IVerificationProgramBackend<BoogieProgramVerificationRequest> backend =
      new BoogieProgramVerificationBackend(options, TextWriter.Null, engine);
    Assert.Throws<NullReferenceException>(() => {
      _ = backend.VerifyAsync(new(null!, null, null, BoogieProgramPreparation.LegacyServer));
    });
  }

  [Theory]
  [InlineData(BoogieProgramPreparation.CliWithRerun)]
  [InlineData(BoogieProgramPreparation.LegacyServer)]
  public async Task InferenceErrorsRetainIdentityAndResultWrapping(BoogieProgramPreparation mode) {
    var options = Options(TextWriter.Null);
    var error = new InvalidOperationException("inference control");
    options.UseResolvedProgram.Add((_, _) => throw error);
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var backend = new BoogieProgramVerificationBackend(options, TextWriter.Null, engine);
    var task = backend.VerifyAsync(new(Parse("procedure P(); implementation P() { assert true; }"),
      "whole-program.bpl", "errors", mode));
    Assert.Same(error, await Assert.ThrowsAsync<InvalidOperationException>(() => task));
    var aggregate = Assert.Throws<AggregateException>(() => task.Result);
    Assert.Same(error, Assert.Single(aggregate.InnerExceptions));
  }

  private static Bpl.Program Parse(string source) {
    Assert.Equal(0, Bpl.Parser.Parse(source, "whole-program.bpl", out var program));
    return program;
  }

  private static DafnyOptions Options(TextWriter output) {
    var options = new DafnyOptions(TextReader.Null, output, output);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.VcsCores = 2;
    options.ProverOptions.Add("PROVER_PATH=" + (Environment.GetEnvironmentVariable("DAFNY_TEST_Z3") ??
      Path.Combine(AppContext.BaseDirectory, "z3", "bin", "z3-5.1.0")));
    return options;
  }
}
