#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.IO;
using System.Threading.Tasks;
using Microsoft.Boogie;

namespace Microsoft.Dafny;

public enum BoogieProgramPreparation { CliWithRerun, LegacyServer }

public record BoogieProgramVerificationRequest(Microsoft.Boogie.Program Program, string? BplFileName,
  string? ProgramId, BoogieProgramPreparation Preparation = BoogieProgramPreparation.CliWithRerun);

/// <summary>
/// Owns the original whole-program native pipeline. Keep its passes, arguments and reporting
/// order: replacing InferAndVerify with task preparation would change legacy behavior.
/// </summary>
public sealed class BoogieProgramVerificationBackend(DafnyOptions options, TextWriter output, ExecutionEngine engine)
  : IVerificationProgramBackend<BoogieProgramVerificationRequest> {
  internal static BoogieProgramVerificationRequest CreateModuleRequest(DafnyOptions options,
    string baseFile, string moduleName, Microsoft.Boogie.Program boogieProgram, string? programId) {
    var moduleId = (programId ?? "main_program_id") + "_" + moduleName;

    string bplFilename;
    if (options.PrintFile != null) {
      bplFilename = options.PrintFile;
    } else {
      string baseName = Cce.NonNull(Path.GetFileName(baseFile));
      baseName = Cce.NonNull(Path.ChangeExtension(baseName, "bpl"));
      bplFilename = Path.Combine(Path.GetTempPath(), baseName);
    }

    bplFilename = DafnyMain.BoogieProgramSuffix(bplFilename, moduleName);
    return new(boogieProgram, bplFilename, 1 < options.VerifySnapshots ? moduleId : null);
  }

  public Task<VerificationProgramResult> VerifyAsync(BoogieProgramVerificationRequest input) {
    var program = input.Program;
    var stats = new PipelineStatistics();
    PipelineOutcome outcome;
    if (input.Preparation == BoogieProgramPreparation.LegacyServer) {
      // The old server resolves directly and has no CLI translation-error rerun.
      if (program.Resolve(options) != 0) {
        return Task.FromResult(BoogieProgramVerificationReporting.Wrap(PipelineOutcome.ResolutionError, stats));
      }
      if (program.Typecheck(options) != 0) {
        return Task.FromResult(BoogieProgramVerificationReporting.Wrap(PipelineOutcome.TypeCheckingError, stats));
      }
    } else {
      var bplFileName = input.BplFileName!;
      Contract.Requires(program != null);
      Contract.Requires(bplFileName != null);
      outcome = engine.ResolveAndTypecheck(program, bplFileName, out _);
      switch (outcome) {
        case PipelineOutcome.Done:
          return Task.FromResult(BoogieProgramVerificationReporting.Wrap(outcome, stats));
        case PipelineOutcome.ResolutionError:
        case PipelineOutcome.TypeCheckingError:
          engine.PrintBplFile(bplFileName, program, false, false, options.PrettyPrint);
          options.OutputWriter.Exception(
            "*** Encountered internal translation error - re-running Boogie to get better debug information");
          var fileNames = new List<string> { bplFileName };
          var reparsedProgram = engine.ParseBoogieProgram(fileNames, true);
          if (reparsedProgram != null) {
            engine.ResolveAndTypecheck(reparsedProgram, bplFileName, out _);
          }
          return Task.FromResult(BoogieProgramVerificationReporting.Wrap(outcome, stats));
        case PipelineOutcome.ResolvedAndTypeChecked:
          break;
        default:
          Contract.Assert(false);
          throw new Cce.UnreachableException();
      }
    }

    engine.EliminateDeadVariables(program);
    engine.CollectModifies(program);
    engine.CoalesceBlocks(program);
    engine.Inline(program);
    // Preserve each route's argument list and the server's late request-id generation.
    var verification = input.Preparation == BoogieProgramPreparation.LegacyServer
      ? engine.InferAndVerify(output, program, stats, input.ProgramId, null, DateTime.UtcNow.Ticks.ToString())
      : engine.InferAndVerify(output, program, stats, input.ProgramId);
    return CompleteAsync(verification, stats);
  }

  private static async Task<VerificationProgramResult> CompleteAsync(Task<PipelineOutcome> verification,
    PipelineStatistics stats) => BoogieProgramVerificationReporting.Wrap(await verification, stats);

}

/// <summary>Compatibility reporting evidence retains the original statistics object.</summary>
public record BoogieProgramVerificationEvidence(PipelineOutcome Outcome, PipelineStatistics Statistics) : IVerificationPayload;

public static class BoogieProgramVerificationReporting {
  public static VerificationProgramResult Wrap(PipelineOutcome outcome, PipelineStatistics stats) => new(
    outcome switch {
      PipelineOutcome.Done => VerificationProgramStatus.Done,
      PipelineOutcome.ResolutionError => VerificationProgramStatus.ResolutionError,
      PipelineOutcome.TypeCheckingError => VerificationProgramStatus.TypeCheckingError,
      PipelineOutcome.ResolvedAndTypeChecked => VerificationProgramStatus.ResolvedAndTypeChecked,
      PipelineOutcome.VerificationCompleted => VerificationProgramStatus.VerificationCompleted,
      _ => VerificationProgramStatus.FatalError
    },
    new(stats.ErrorCount, stats.InconclusiveCount, stats.TimeoutCount, stats.OutOfResourceCount, stats.OutOfMemoryCount),
    new BoogieProgramVerificationEvidence(outcome, stats));

  public static (PipelineOutcome Outcome, PipelineStatistics Statistics) GetNative(VerificationProgramResult result) =>
    result.Payload is BoogieProgramVerificationEvidence evidence
      ? (evidence.Outcome, evidence.Statistics)
      : throw new InvalidOperationException("Whole-program reporting requires native evidence");
}
