using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Dafny;

namespace DafnyDriver.Commands;

public record CliCanVerifyState {
  public Func<IVerificationWork, bool> TaskFilter = _ => true;
  public readonly TaskCompletionSource Finished = new();
  public int CompletedCount = 0;
  public readonly ConcurrentQueue<(IVerificationWork Task, VerificationWorkCompleted Result)> CompletedParts = new();
  private readonly Dictionary<VerificationWorkId, int> partOrder = new();
  public int TaskCount;
  public Microsoft.Dafny.ProofDependencyManager? ProofDependencies;

  public void RegisterPart(IVerificationWork part) {
    partOrder.Add(part.Source.Id, TaskCount);
    Interlocked.Increment(ref TaskCount);
  }

  // Solver completion order is arbitrary. Report the original preparation order
  // without rescheduling tasks or replacing any of their result evidence.
  // Source IDs also identify the seeded copies made after preparation.
  public IEnumerable<(IVerificationWork Task, VerificationWorkCompleted Result)> CompletedInPreparationOrder() =>
    CompletedParts.Select(part => (Part: part, Order: partOrder[part.Task.Source.Id]))
      .OrderBy(part => part.Order).Select(part => part.Part);
}
