using System.Diagnostics;
using System.Text;

namespace DafnyB3;

public sealed record WorkerCommand(string Executable, IReadOnlyList<string> Arguments);
public sealed record TransportReceipt(string StandardError, bool StandardErrorTruncated);
/// <summary>A complete, correlated account of every obligation, proved or not.</summary>
public sealed record WorkerReport(IReadOnlyDictionary<string, Outcome> Outcomes, TransportReceipt Receipt,
  long? ResourceCount = null, int? ReturnPath = null) {
  public bool AllProved => Outcomes.Count != 0 && Outcomes.Values.All(o => o == Outcome.Proved);
}

/// <summary>
/// Owns a worker for sequential requests. A worker that cannot serve another request is reaped
/// before the next call starts a replacement. Use one client per scheduler slot.
/// The executable and arguments are explicit and must identify a trusted worker implementation.
/// </summary>
public sealed class WorkerClient : IAsyncDisposable {
  private readonly WorkerCommand command;
  private readonly bool reuse;
  private readonly Func<Process, CancellationToken, Task> reap;
  private Process? worker;
  private CancellationTokenSource? lifetime;
  private Task<TransportReceipt>? drain;
  private bool disposed;
  internal int? WorkerProcessId => worker?.Id;

  public WorkerClient(WorkerCommand command, bool reuse = true)
    : this(command, reuse, (process, token) => process.WaitForExitAsync(token)) {
  }

  private WorkerClient(WorkerCommand command, bool reuse, Func<Process, CancellationToken, Task> reap) {
    this.command = command;
    this.reuse = reuse;
    this.reap = reap;
  }

  public async ValueTask DisposeAsync() {
    disposed = true;
    await StopAsync();
  }

  public const int MaxStandardErrorBytes = 8192;

  // Allow time for startup, translation between checks, and solver/transport cleanup.
  public static TimeSpan GoalProgressDeadline(TimeSpan goalLimit) => goalLimit + TimeSpan.FromSeconds(30);

  public static Task<TransportReceipt> CheckAsync(WorkerCommand command, Request request,
    TimeSpan deadline, CancellationToken cancellationToken = default) =>
    CheckAsync(command, request, deadline, cancellationToken, (process, token) => process.WaitForExitAsync(token));

  internal static async Task<TransportReceipt> CheckAsync(WorkerCommand command, Request request,
    TimeSpan deadline, CancellationToken cancellationToken, Func<Process, CancellationToken, Task> reap) {
    await using var client = new WorkerClient(command, reuse: false, reap);
    return (await client.RunAsync(request, deadline, cancellationToken, requireProof: true)).Receipt;
  }

  /// <summary>
  /// Like <see cref="CheckAsync"/>, but an obligation that was not proved is a result, not an error: the
  /// worker must still complete the whole manifest, and exit 0 if and only if it proved all of it, or 1
  /// otherwise. Every transport, framing or correlation failure still throws. For a request that
  /// asks for goal progress, the deadline is an inactivity limit renewed by each valid progress frame.
  /// </summary>
  public static async Task<WorkerReport> VerifyAsync(WorkerCommand command, Request request,
    TimeSpan deadline, CancellationToken cancellationToken = default) {
    await using var client = new WorkerClient(command, reuse: false);
    return await client.VerifyAsync(request, deadline, cancellationToken);
  }

  /// <summary>
  /// Verifies a request, keeping the worker only if it confirms readiness for the next request.
  /// Calls on this client, including disposal, must be sequential.
  /// </summary>
  public Task<WorkerReport> VerifyAsync(Request request, TimeSpan deadline, CancellationToken cancellationToken = default) =>
    RunAsync(request, deadline, cancellationToken, requireProof: false);

  private async Task<WorkerReport> RunAsync(Request request, TimeSpan deadline, CancellationToken cancellationToken,
    bool requireProof) {
    ObjectDisposedException.ThrowIf(disposed, this);
    Protocol.Validate(request);
    request = request with { Obligations = request.Obligations.ToArray() };
    if (deadline <= TimeSpan.Zero || deadline > TimeSpan.FromHours(1)) {
      throw new ArgumentOutOfRangeException(nameof(deadline));
    }
    using var timeout = CancellationTokenSource.CreateLinkedTokenSource(cancellationToken);
    timeout.CancelAfter(deadline);
    Task? send = null;
    Exception? primaryError = null;
    var retainWorker = false;
    try {
      timeout.Token.ThrowIfCancellationRequested();
      if (worker is { HasExited: true }) { await StopAsync(); }
      timeout.Token.ThrowIfCancellationRequested();
      var process = worker ?? Start(request);
      // Writing and reading run concurrently: neither a full stdin nor stderr pipe can block reads.
      send = SendAsync(process.StandardInput.BaseStream, request, timeout.Token);
      var ledger = new ResponseLedger(request);
      var ready = false;
      while (await Protocol.ReadAsync<Response>(process.StandardOutput.BaseStream, timeout.Token) is { } response) {
        if (response.Kind == Protocol.WorkerReady) {
          if (!reuse || request.Version != Protocol.SourceVersion ||
              response.Outcome is not (Outcome.Proved or Outcome.Failed) || response.ReturnPath != null) {
            throw new ProtocolException("Unexpected worker readiness");
          }
          ledger.Accept(response with { Kind = "complete" });
          ready = true;
          break;
        }
        ledger.Accept(response);
        if (response.Kind == "goal-completed") {
          timeout.CancelAfter(deadline);
        }
      }
      await send;
      TransportReceipt receipt;
      if (ready) {
        // A reusable response has no diagnostic on stderr. The readiness frame commits the result
        // after solver cleanup; the process and its pipes remain open for the next request.
        if (drain is { IsCompleted: true } completedDrain) { await completedDrain; }
        receipt = new TransportReceipt("", false);
      } else {
        process.StandardInput.BaseStream.Close();
        await process.WaitForExitAsync(timeout.Token);
        receipt = await drain!.WaitAsync(timeout.Token);
      }
      timeout.Token.ThrowIfCancellationRequested();
      if (requireProof) {
        if (process.ExitCode != 0) { throw new ProtocolException("Worker exited unsuccessfully"); }
        ledger.RequireProved();
        return new WorkerReport(ledger.RequireComplete(), receipt, ledger.ResourceCount);
      }
      var outcomes = ledger.RequireComplete();
      if (!ready && process.ExitCode != (ledger.AllProved ? 0 : 1)) {
        throw new ProtocolException("Worker exit status does not match its results");
      }
      retainWorker = ready;
      return new WorkerReport(outcomes, receipt, ledger.ResourceCount, ledger.ReturnPath);
    } catch (OperationCanceledException) when (request.ReportProgress && timeout.IsCancellationRequested &&
                                               !cancellationToken.IsCancellationRequested) {
      primaryError = new ProtocolException("Worker deadline expired without goal progress or clean exit");
      throw primaryError;
    } catch (Exception error) {
      primaryError = error;
      throw;
    } finally {
      timeout.Cancel();
      try {
        if (!retainWorker) { await StopAsync(); }
      } catch (Exception cleanupError) when (primaryError != null) {
        // Retain the operation failure first, rather than replacing it with a cleanup timeout.
        throw new AggregateException("Worker operation and cleanup failed", primaryError, cleanupError);
      } finally {
        await ObserveAsync(send);
      }
    }
  }

  private Process Start(Request request) {
    var process = new Process {
      StartInfo = new ProcessStartInfo(command.Executable) {
        UseShellExecute = false, CreateNoWindow = true,
        RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true
      }
    };
    foreach (var argument in command.Arguments) { process.StartInfo.ArgumentList.Add(argument); }
    if (reuse && request.Version == Protocol.SourceVersion) {
      process.StartInfo.Environment[Protocol.WorkerSessionVariable] = "1";
    } else {
      process.StartInfo.Environment.Remove(Protocol.WorkerSessionVariable);
    }
    try {
      if (!process.Start()) { throw new ProtocolException("Worker did not start"); }
    } catch {
      process.Dispose();
      throw;
    }
    worker = process;
    lifetime = new CancellationTokenSource();
    drain = DrainAsync(process.StandardError.BaseStream, lifetime.Token);
    return process;
  }

  private async Task StopAsync() {
    if (worker is not { } process) { return; }
    worker = null;
    using (process)
    using (lifetime) {
      try {
        process.StandardInput.BaseStream.Close();
        if (reuse && !process.HasExited) {
          // EOF lets a live B3 worker stop its solver, even when cancellation races solver startup.
          using var grace = new CancellationTokenSource(TimeSpan.FromSeconds(3));
          try { await process.WaitForExitAsync(grace.Token); }
          catch (OperationCanceledException) when (grace.IsCancellationRequested) { }
        }
      } finally {
        try {
          try {
            if (!process.HasExited) { process.Kill(entireProcessTree: true); }
          } catch (InvalidOperationException) { /* Already exited. */ }
          using var cleanup = new CancellationTokenSource(TimeSpan.FromSeconds(5));
          await reap(process, cleanup.Token);
        } finally {
          lifetime?.Cancel();
          await ObserveAsync(drain);
          lifetime = null;
          drain = null;
        }
      }
    }
  }

  // A worker that verifies stops when its input ends, which the operating system sees to if this process is killed
  // (issue 794). So its input stays open until it has answered. The version 1 scaffold reads to the end before it answers.
  private static async Task SendAsync(Stream stream, Request request, CancellationToken token) {
    await Protocol.WriteAsync(stream, request, token);
    if (request.Version == Protocol.Version) { stream.Close(); }
  }

  private static async Task ObserveAsync(Task? task) {
    if (task == null) { return; }
    try { await task.WaitAsync(TimeSpan.FromSeconds(5)); }
    catch (Exception) { /* Primary operation already failed; observe bounded cleanup I/O. */ }
  }

  private static async Task<TransportReceipt> DrainAsync(Stream stream, CancellationToken token) {
    var retained = new MemoryStream();
    var buffer = new byte[4096];
    var truncated = false;
    int count;
    while ((count = await stream.ReadAsync(buffer, token)) != 0) {
      var keep = Math.Min(count, MaxStandardErrorBytes - (int)retained.Length);
      retained.Write(buffer, 0, keep);
      truncated |= keep != count;
    }
    return new TransportReceipt(Encoding.UTF8.GetString(retained.ToArray()), truncated);
  }
}
