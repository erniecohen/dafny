#nullable enable
using System.Threading.Tasks;

namespace Microsoft.Dafny;

/// <summary>Whole-program execution stages, not per-task proof outcomes.</summary>
public enum VerificationProgramStatus {
  FatalError, Done, ResolutionError, TypeCheckingError, ResolvedAndTypeChecked, VerificationCompleted
}

/// <summary>The failure counters used by the historical whole-program CLI acceptance policy.</summary>
public record VerificationProgramFailures(int Errors = 0, int Inconclusive = 0, int Timeouts = 0,
  int OutOfResource = 0, int OutOfMemory = 0) {
  public bool IsEmpty => Errors == 0 && Inconclusive == 0 && Timeouts == 0 && OutOfResource == 0 && OutOfMemory == 0;
}

/// <summary>
/// Completion of an opaque whole-program operation. Done may mean verification was disabled;
/// neither Completed nor Succeeded certifies per-task proof success or audited stream closure.
/// Optional evidence retains backend reporting data without reconstructing native statistics.
/// </summary>
public record VerificationProgramResult(VerificationProgramStatus Status, VerificationProgramFailures Failures,
  IVerificationPayload? Payload = null) {
  public bool Completed => Status is VerificationProgramStatus.Done or VerificationProgramStatus.VerificationCompleted;
  public bool Succeeded => Completed && Failures.IsEmpty;

  // Select a representative stage/evidence, not aggregate counters or proof acceptance.
  // Preserve the ordered legacy module fold, including Done followed by VerificationCompleted.
  public static VerificationProgramResult Merge(VerificationProgramResult first, VerificationProgramResult second) =>
    (first.Status is VerificationProgramStatus.VerificationCompleted or VerificationProgramStatus.Done) &&
    second.Status != VerificationProgramStatus.VerificationCompleted ? second : first;
}

/// <summary>
/// A compatibility seam for backends that execute an entire translated program. This does not
/// invent task identities or a work manifest for an execution API that does not expose them.
/// </summary>
public interface IVerificationProgramBackend<in TInput> {
  Task<VerificationProgramResult> VerifyAsync(TInput input);
}
