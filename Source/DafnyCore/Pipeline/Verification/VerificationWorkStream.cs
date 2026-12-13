#nullable enable
using System;
using System.Reactive.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// A run has exactly one terminal result followed by clean observable completion.
/// Validation holds the result pending; native auditing preserves immediate publication.
/// Progress is forwarded immediately; backend evidence and original errors are preserved.
/// </summary>
internal static class VerificationWorkStream {
  public static IObservable<VerificationWorkStatus> Validate(IObservable<VerificationWorkStatus> source) =>
    Check(source, publishBeforeClosure: false);

  /// <summary>
  /// Audit native closure without moving the engine's result publication point. After the caller
  /// requested cancellation, the native engine reports it by closing with <see cref="VerificationWorkStale"/>
  /// last and no result, or by a <see cref="VerificationWorkStale"/> after its result when its teardown is
  /// cancelled. The first is <see cref="VerificationWorkCancelledException"/>; the second is forwarded.
  /// </summary>
  public static IObservable<VerificationWorkStatus> Audit(IObservable<VerificationWorkStatus> source,
    Func<bool> cancellationRequested) =>
    Check(source, publishBeforeClosure: true, cancellationRequested);

  private static IObservable<VerificationWorkStatus> Check(IObservable<VerificationWorkStatus> source,
    bool publishBeforeClosure, Func<bool>? cancellationRequested = null) =>
    Observable.Create<VerificationWorkStatus>(observer => {
      VerificationWorkCompleted? terminal = null;
      VerificationWorkStatus? last = null;
      var stopped = false;
      bool Cancelled() => cancellationRequested != null && cancellationRequested();
      void Fail(Exception error) {
        stopped = true;
        observer.OnError(error);
      }
      return source.Synchronize().Subscribe(status => {
        if (stopped) { return; }
        last = status;
        if (terminal != null) {
          if (status is VerificationWorkStale && Cancelled()) {
            observer.OnNext(status);
            return;
          }
          Fail(new InvalidOperationException("Verification work emitted a status after its terminal result"));
        } else if (status is VerificationWorkCompleted completed) {
          if (completed.Result == null || !Enum.IsDefined(completed.Result.Outcome)) {
            Fail(new InvalidOperationException("Verification work emitted an invalid terminal result"));
          } else {
            terminal = completed;
            if (publishBeforeClosure) { observer.OnNext(terminal); }
          }
        } else if (status is VerificationWorkStale or VerificationWorkQueued or VerificationWorkRunning) {
          observer.OnNext(status);
        } else {
          Fail(new InvalidOperationException("Verification work emitted an unknown status"));
        }
      }, error => {
        if (!stopped) { Fail(error); }
      }, () => {
        if (stopped) { return; }
        if (terminal == null) {
          Fail(last is VerificationWorkStale && Cancelled()
            ? new VerificationWorkCancelledException()
            : new InvalidOperationException("Verification work completed without a terminal result"));
        } else {
          if (!publishBeforeClosure) { observer.OnNext(terminal); }
          observer.OnCompleted();
        }
      });
    });
}

/// <summary>Requested cancellation closed the work before it produced a result: it was not run, not a tool error.</summary>
public sealed class VerificationWorkCancelledException()
  : OperationCanceledException("Verification work was cancelled before it produced a result");
