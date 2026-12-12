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
  public VerificationRun? Run;
  private readonly HashSet<VerificationWorkId> received = new();
  public int CompletedCount { get { lock (received) { return received.Count; } } }
  public readonly ConcurrentQueue<(IVerificationWork Task, VerificationWorkCompleted Result)> CompletedParts = new();
  private readonly Dictionary<VerificationWorkId, int> partOrder = new();
  // A started run fixes the expected work; registration alone counts it otherwise.
  public int TaskCount { get { lock (partOrder) { return Run?.ExpectedCount ?? partOrder.Count; } } }
  public Microsoft.Dafny.ProofDependencyManager? ProofDependencies;

  public int RecordCompletion(IVerificationWork task, VerificationWorkCompleted result) {
    lock (received) {
      if (Run == null || !Run.HasResult(task, result.Result) || !received.Add(task.Source.Id)) {
        throw new InvalidOperationException("CLI received an unexpected verification result");
      }
      CompletedParts.Enqueue((task, result));
      return received.Count;
    }
  }

  public void RegisterPart(IVerificationWork part) {
    lock (partOrder) {
      partOrder.Add(part.Source.Id, partOrder.Count);
    }
  }

  // Solver completion order is arbitrary. Report the original preparation order
  // without rescheduling tasks or replacing any of their result evidence.
  // Source IDs also identify the seeded copies made after preparation.
  public IEnumerable<(IVerificationWork Task, VerificationWorkCompleted Result)> CompletedInPreparationOrder() =>
    CompletedParts.Select(part => (Part: part, Order: partOrder[part.Task.Source.Id]))
      .OrderBy(part => part.Order).Select(part => part.Part);
}
