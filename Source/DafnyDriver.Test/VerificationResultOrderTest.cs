using DafnyDriver.Commands;
using Microsoft.Dafny;

namespace DafnyDriver.Test;

public class VerificationResultOrderTest {
  private sealed class Work(string scope, int part) : IVerificationWork {
    public VerificationSource Source { get; } = new(new VerificationWorkId(scope, part), Token.NoToken, Token.NoToken);
    public VerificationWorkStatus CacheStatus => new VerificationWorkStale();
    public bool IsIdle => true;
    public IVerificationWork FromSeed(int seed) => new Work(scope, part);
    public IObservable<VerificationWorkStatus>? TryRun() => throw new NotSupportedException();
    public void Cancel() => throw new NotSupportedException();
  }

  private static VerificationWorkCompleted Result(VerificationOutcome outcome) =>
    new(new VerificationWorkResult(outcome));

  [Theory]
  [InlineData(0, 1, 2)]
  [InlineData(0, 2, 1)]
  [InlineData(1, 0, 2)]
  [InlineData(1, 2, 0)]
  [InlineData(2, 0, 1)]
  [InlineData(2, 1, 0)]
  public void CompletionPermutationsPreservePreparedScopesBatchesAndEvidence(int first, int second, int third) {
    var state = new CliCanVerifyState();
    IVerificationWork[] parts = [new Work("M.F (well-formedness)", 0),
      new Work("M.F (correctness)", 0), new Work("M.F (correctness)", 1)];
    var evidence = new[] { Result(VerificationOutcome.Verified), Result(VerificationOutcome.Failed),
      Result(VerificationOutcome.ResourceExhaustion) };
    foreach (var part in parts) { state.RegisterPart(part); }
    foreach (var index in new[] { first, second, third }) {
      state.CompletedParts.Enqueue((parts[index], evidence[index]));
    }

    Assert.Equal(3, state.TaskCount);
    var ordered = state.CompletedInPreparationOrder().ToList();
    Assert.Equal(parts.Length, ordered.Count);
    for (var index = 0; index < parts.Length; index++) {
      Assert.Same(parts[index], ordered[index].Task);
      Assert.Same(evidence[index], ordered[index].Result);
    }
  }

  [Fact]
  public void SeededCopiesRetainTheirPreparedIdentityAndEvidence() {
    var state = new CliCanVerifyState();
    var original = new Work("M.F", 0);
    state.RegisterPart(original);
    var seeded = original.FromSeed(7);
    var result = Result(VerificationOutcome.Failed);
    state.CompletedParts.Enqueue((seeded, result));

    var reported = Assert.Single(state.CompletedInPreparationOrder());
    Assert.NotSame(original, reported.Task);
    Assert.Same(seeded, reported.Task);
    Assert.Same(result, reported.Result);
  }

  [Fact]
  public void OrderingDoesNotDropDuplicateCompletions() {
    var state = new CliCanVerifyState();
    var part = new Work("M.F", 0);
    state.RegisterPart(part);
    var valid = Result(VerificationOutcome.Verified);
    var invalid = Result(VerificationOutcome.Failed);
    state.CompletedParts.Enqueue((part, valid));
    state.CompletedParts.Enqueue((part, invalid));

    Assert.Equal(new[] { valid, invalid }, state.CompletedInPreparationOrder().Select(p => p.Result));
  }

  [Fact]
  public void UnregisteredCompletionIsRejected() {
    var state = new CliCanVerifyState();
    state.CompletedParts.Enqueue((new Work("M.F", 0), Result(VerificationOutcome.Verified)));
    Assert.Throws<KeyNotFoundException>(() => state.CompletedInPreparationOrder().ToList());
  }

  [Fact]
  public void DuplicatePreparedIdentityIsRejected() {
    var state = new CliCanVerifyState();
    state.RegisterPart(new Work("M.F", 0));
    Assert.Throws<ArgumentException>(() => state.RegisterPart(new Work("M.F", 0)));
  }
}
