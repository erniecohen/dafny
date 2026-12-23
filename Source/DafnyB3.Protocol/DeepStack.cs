namespace DafnyB3;

/// <summary>
/// Runs recursive work on a dedicated thread with a stack of a given size. A pool thread's stack is small and
/// fixed by the platform, and the work is recursive in the nesting of the program it handles: a string literal
/// of n characters alone is a term nested n levels deep. On its own thread the work has a stack that does not
/// depend on which thread happened to call it, so the same program is handled the same way every time.
/// </summary>
public static class DeepStack {
  public static Task<T> RunAsync<T>(Func<T> work, int maxStackSize, CancellationToken cancellationToken = default) {
    if (maxStackSize < 0) { throw new ArgumentOutOfRangeException(nameof(maxStackSize)); }
    cancellationToken.ThrowIfCancellationRequested();
    var completion = new TaskCompletionSource<T>(TaskCreationOptions.RunContinuationsAsynchronously);
    var thread = new Thread(() => {
      try {
        completion.SetResult(work());
      } catch (Exception error) {
        completion.SetException(error);
      }
    }, maxStackSize) { IsBackground = true, Name = "B3 deep stack" };
    thread.Start();
    return completion.Task;
  }
}
