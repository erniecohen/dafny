using System.Collections;
using System.Reactive;
using System.Reactive.Linq;
using System.Reactive.Threading.Tasks;
using DafnyB3;
using DafnyB3.Backend;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyDriver.Test;

/// <summary>Cancelling and running one B3 work item again: at most one run is under way, and none is lost.</summary>
public class B3VerificationWorkTests {
  /// <summary>
  /// The gate finds an existing log before verification. A file that another run creates in the meantime is not
  /// overwritten either.
  /// </summary>
  [Fact]
  public async Task ALogCreatedDuringTheRunIsNotOverwritten() {
    var directory = Directory.CreateTempSubdirectory("b3-log-");
    try {
      var path = Path.Combine(directory.FullName, "status.csv");
      var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
      options.Set(CommonOptionBag.VerificationLogFormat, [$"csv;LogFileName={path}"]);
      Assert.Null(B3VerificationLogger.ConfigurationConflict(options));
      var logger = new B3VerificationLogger(options);
      File.WriteAllText(path, "other run");
      Assert.Contains("already exists", B3VerificationLogger.ConfigurationConflict(options));
      await Assert.ThrowsAsync<IOException>(logger.Finish);
      Assert.Equal("other run", File.ReadAllText(path));
      // Control: without the file, the same logger writes its log.
      File.Delete(path);
      await logger.Finish();
      Assert.StartsWith("TestResult.DisplayName,", File.ReadAllText(path));
    } finally {
      directory.Delete(true);
    }
  }

  private static readonly TimeSpan Limit = TimeSpan.FromMinutes(2);

  /// <summary>
  /// Issue 785. The first run is held at the point where it asks for its worker's arguments, so it is still ending
  /// while the later runs are requested. The worker is not reached, so each run that starts ends in a tool error.
  /// </summary>
  [Fact]
  public async Task ARunRequestedWhileACancelledOneIsEndingRunsAfterIt() {
    using var arguments = new HeldArguments();
    var work = Work(arguments);
    Assert.True(work.IsIdle);
    var first = Statuses(work.TryRun());
    Assert.True(arguments.Entered.Wait(Limit));
    // Control: a run that is not cancelled is not repeated.
    Assert.Null(work.TryRun());

    work.Cancel();
    var second = Statuses(work.TryRun());
    // Nor is a queued one.
    Assert.Null(work.TryRun());
    // Cancelling the queued run, as retiring its compilation does, ends it without waiting for the first.
    work.Cancel();
    Assert.Equal(["Queued", "Stale", "Cancelled"], await second.WaitAsync(Limit));
    Assert.False(work.IsIdle);
    Assert.False(first.IsCompleted);

    var third = Statuses(work.TryRun());
    // The third run waits for the first, although the second has reported its end. This can only miss a defect.
    Assert.False(arguments.EnteredAgain.Wait(TimeSpan.FromSeconds(1)));
    Assert.False(work.IsIdle);
    arguments.Release.Set();
    Assert.Equal(["Running", "Stale", "Cancelled"], await first.WaitAsync(Limit));
    Assert.Equal(["Queued", "Running", "ToolError"], await third.WaitAsync(Limit));
    Assert.Equal(2, arguments.Runs);
    Assert.True(SpinWait.SpinUntil(() => work.IsIdle, Limit));
  }

  private static B3VerificationWork Work(IReadOnlyList<string> arguments) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null) { TimeLimit = 60 };
    Assert.Equal(0, Bpl.Parser.Parse("procedure Q(); implementation Q() { assert false; }", "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var missing = Path.Combine(AppContext.BaseDirectory, "no-such-worker");
    return new B3VerificationWork(options, new B3Configuration(new WorkerCommand(missing, arguments)), program,
      Assert.Single(B3VerificationBackend.SelectedImplementations(options, program)));
  }

  private static async Task<string[]> Statuses(IObservable<VerificationWorkStatus>? run) {
    Assert.NotNull(run);
    var notifications = await run.Materialize().ToList().ToTask();
    return notifications.Where(n => n.Kind != NotificationKind.OnCompleted).Select(n => n switch {
      { Kind: NotificationKind.OnError, Exception: VerificationWorkCancelledException } => "Cancelled",
      { Kind: NotificationKind.OnError } => n.Exception!.ToString(),
      { Value: VerificationWorkCompleted completed } => completed.Result.Outcome.ToString(),
      _ => n.Value.GetType().Name.Replace("VerificationWork", "")
    }).ToArray();
  }

  /// <summary>The arguments of a worker. Every run reads them once, and none gets past them before the release.</summary>
  private sealed class HeldArguments : IReadOnlyList<string>, IDisposable {
    private int runs;
    public readonly ManualResetEventSlim Entered = new(), EnteredAgain = new(), Release = new();
    public int Runs => Volatile.Read(ref runs);
    public int Count => 0;
    public string this[int index] => throw new ArgumentOutOfRangeException(nameof(index));
    public IEnumerator<string> GetEnumerator() {
      (Interlocked.Increment(ref runs) == 1 ? Entered : EnteredAgain).Set();
      Assert.True(Release.Wait(Limit));
      return Enumerable.Empty<string>().GetEnumerator();
    }
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    public void Dispose() { Entered.Dispose(); EnteredAgain.Dispose(); Release.Dispose(); }
  }
}
