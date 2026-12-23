using DafnyB3.Backend;
using Microsoft.Dafny;
using Microsoft.Dafny.LanguageServer;
using Microsoft.Dafny.LanguageServer.Workspace;
using Xunit;

namespace DafnyDriver.Test;

/// <summary>
/// The language server's choice of a project's backend: the precedence of the server's command line over a project
/// file, as for dafny verify, and the same gate. A rejected selection never falls back to native verification.
/// </summary>
public class B3IdeVerificationBackendsTests {
  // Any existing file passes the existence checks; nothing here starts the worker.
  private static readonly FileInfo Existing = new(typeof(B3IdeVerificationBackendsTests).Assembly.Location);

  private static DafnyOptions Options(string backend = "boogie", bool worker = false) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(B3Options.VerificationBackend, backend);
    options.Set(BoogieOptionBag.VerificationTimeLimit, 30u);
    if (worker) {
      options.Set(B3Options.Worker, Existing);
      options.Set(B3Options.Solver, Existing);
    }
    return options;
  }

  [Fact]
  public void AnExplicitServerSelectionOverridesTheProject() {
    var none = new B3IdeVerificationBackends([], Options());
    Assert.All(B3Options.All, option => Assert.False(none.ServerValuePrevails(option)));

    var b3 = new B3IdeVerificationBackends([B3Options.VerificationBackend], Options("b3"));
    Assert.True(b3.ServerValuePrevails(B3Options.VerificationBackend));
    Assert.False(b3.ServerValuePrevails(B3Options.Worker));

    // As for dafny verify, an explicit native selection leaves the project's worker and solver dormant.
    var native = new B3IdeVerificationBackends([B3Options.VerificationBackend], Options());
    Assert.True(native.ServerValuePrevails(B3Options.Worker));
    Assert.True(native.ServerValuePrevails(B3Options.Solver));

    var worker = new B3IdeVerificationBackends([B3Options.Worker], Options());
    Assert.True(worker.ServerValuePrevails(B3Options.Worker));
    Assert.False(worker.ServerValuePrevails(B3Options.VerificationBackend));
    Assert.False(worker.ServerValuePrevails(BoogieOptionBag.Cores));
  }

  [Fact]
  public void TheGateOfDafnyVerifyAppliesAndRejectionsNeverVerifyNatively() {
    var backends = new B3IdeVerificationBackends([], Options());
    var native = backends.Choose(Options());
    Assert.True(native.IsNative);
    Assert.Empty(native.Errors);

    var selected = backends.Choose(Options("b3", worker: true));
    Assert.False(selected.IsNative);
    Assert.Empty(selected.Errors);
    Assert.Contains(selected.Warnings, warning => warning.Contains("verification details on hover"));
    Assert.Equal(VerificationBackendOptions.B3, selected.CreateRequest!(null!, null!).Backend);

    AssertRejected(backends.Choose(Options("b3")), "requires --b3-worker");
    AssertRejected(backends.Choose(Options(worker: true)), "require --verification-backend b3");
    var cached = Options("b3", worker: true);
    cached.Set(LanguageServer.VerifySnapshots, 1u);
    AssertRejected(backends.Choose(cached), "cannot be combined with --cache-verification");
    var limit = Options("b3", worker: true);
    limit.Set(BoogieOptionBag.VerificationTimeLimit, 0u);
    AssertRejected(backends.Choose(limit), "--verification-time-limit");
  }

  /// <summary>
  /// The server takes --log-format from the options of dafny verify, but writes no verification log, so B3 rejects it
  /// rather than accept it and write nothing. An empty list is no request, and native projects are unaffected.
  /// </summary>
  [Fact]
  public void TheServerRejectsALogItWouldNotWrite() {
    var explicitLog = new B3IdeVerificationBackends([CommonOptionBag.VerificationLogFormat], Options());
    var logged = Options("b3", worker: true);
    logged.Set(CommonOptionBag.VerificationLogFormat, new List<string> { "json" });
    AssertRejected(explicitLog.Choose(logged), "cannot be combined with --log-format on dafny server");

    var none = Options("b3", worker: true);
    none.Set(CommonOptionBag.VerificationLogFormat, new List<string>());
    Assert.NotNull(explicitLog.Choose(none).CreateRequest);
    var nativeLogged = Options();
    nativeLogged.Set(CommonOptionBag.VerificationLogFormat, new List<string> { "json" });
    Assert.True(explicitLog.Choose(nativeLogged).IsNative);
  }

  // A rejected project has its errors and no request: its compilation stops before parsing.
  private static void AssertRejected(IdeVerificationBackend backend, string reason) {
    Assert.Null(backend.CreateRequest);
    Assert.Contains(backend.Errors, error => error.Contains(reason));
  }
}
