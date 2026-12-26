using System;
using System.IO;
using System.Linq;
using System.Threading;
using System.Threading.Channels;
using System.Threading.Tasks;
using DafnyB3.Backend;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Extensions;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Util;
using Microsoft.Dafny.LanguageServer.Workspace;
using Microsoft.Dafny.LanguageServer.Workspace.Notifications;
using OmniSharp.Extensions.LanguageServer.Client;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Dafny.LanguageServer.Handlers.Custom;
using OmniSharp.Extensions.JsonRpc;
using OmniSharp.Extensions.LanguageServer.Protocol.Document;
using OmniSharp.Extensions.LanguageServer.Protocol;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using OmniSharp.Extensions.LanguageServer.Server;
using Xunit;
using Xunit.Abstractions;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.B3;

/// <summary>
/// The language server verifies a project that selects <c>--verification-backend b3</c> with the B3 worker, as
/// <c>dafny verify</c> does, and never natively. The worker runs with the pinned Z3.
/// </summary>
public class B3LanguageServerTest : ClientBasedLanguageServerTest {
  // Native verification proves it; the B3 backend reports that it does not support it: the inner loop ends a branch
  // of an if that ends the outer loop's body, so Boogie's graph has a back edge to a block that is not the head of a
  // loop (docs/dev/b3/backend.md, "Gotos"). Which of the two a verdict comes from is therefore visible in the
  // diagnostics. The same program is B3BackendTests' unsupported control.
  private const string BackendWitness = @"
method Outside(n: nat) decreases * {
  var k := n;
  while true decreases * {
    assert n >= 0;
    if k == 7 { while k > 0 decreases * { k := k - 1; } }
  }
}
";

  private const string Mixed = @"
method Proved(x: int) returns (y: int) ensures y > x { y := x + 1; }
method Refuted(x: int) returns (y: int) ensures y > x { y := x; }
method Vacuous() { assert false; }
";

  private static string Worker => Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll");

  private static string Solver => Environment.GetEnvironmentVariable("DAFNY_TEST_Z3") ??
                                  Path.Combine(AppContext.BaseDirectory, "z3", "bin",
                                    "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : ""));

  private static string Toml(string path) => "\"" + path.Replace("\\", "/") + "\"";

  private static string B3Project(bool worker = true) => $@"[options]
verification-backend = ""b3""
{(worker ? $"b3-worker = {Toml(Worker)}" : "")}
b3-solver = {Toml(Solver)}
";

  private const string NativeProject = "[options]\n";

  private readonly TestNotificationReceiver<VerificationStatusGutter> gutters;

  protected override void InitialiseClientHandler(LanguageClientOptions options) {
    base.InitialiseClientHandler(options);
    options.AddHandler(DafnyRequestNames.VerificationStatusGutter,
      NotificationHandler.For<VerificationStatusGutter>(gutters.NotificationReceived));
  }

  // The options given to the server on its command line.
  private System.CommandLine.Option[] explicitServerOptions = [];

  protected override void ServerOptionsAction(LanguageServerOptions serverOptions) {
    var explicitOptions = explicitServerOptions;
    serverOptions.Services.AddSingleton<IIdeVerificationBackends>(provider =>
      new B3IdeVerificationBackends(explicitOptions, provider.GetRequiredService<DafnyOptions>()));
  }

  private async Task<(TextDocumentItem Project, TextDocumentItem Source)> Open(string project, string source) {
    var directory = GetFreshTempPath();
    var projectFile = CreateTestDocument(project, Path.Combine(directory, DafnyProject.FileName));
    await client.OpenDocumentAndWaitAsync(projectFile, CancellationToken);
    var document = CreateTestDocument(source, Path.Combine(directory, "source.dfy"));
    await client.OpenDocumentAndWaitAsync(document, CancellationToken);
    return (projectFile, document);
  }

  private void Replace(ref TextDocumentItem document, string text) {
    var lines = document.Text.Split('\n');
    ApplyChange(ref document, new Range(0, 0, lines.Length - 1, lines[^1].Length), text);
    document = document with { Text = text };
  }

  private async Task<Diagnostic[]> Errors(TextDocumentItem document) =>
    await GetLastDiagnostics(document, DiagnosticSeverity.Error);

  private static void AssertAny(Diagnostic[] diagnostics, string text) =>
    Assert.True(diagnostics.Any(d => d.Message.Contains(text)),
      $"no diagnostic contains '{text}': {string.Join(" | ", diagnostics.Select(d => d.Message))}");

  [Fact]
  public async Task B3ProvesTheCorrectAndReportsTheFailing() {
    var (_, document) = await Open(B3Project(), Mixed);
    var errors = await Errors(document);
    // Positive: Proved has no error. Negative: Refuted's postcondition fails. Vacuity: assert false fails.
    Assert.Equal(new[] { 2, 3 }, errors.Select(e => e.Range.Start.Line).Distinct().Order().ToArray());
    Assert.All(errors, e => Assert.DoesNotContain("does not support", e.Message));

    // An edit gives a fresh result: once Refuted is fixed, only the vacuity control fails.
    ApplyChange(ref document, new Range(2, 56, 2, 63), "y := x + 1;");
    errors = await Errors(document);
    Assert.Equal(new[] { 3 }, errors.Select(e => e.Range.Start.Line).Distinct().ToArray());
  }

  /// <summary>
  /// An edit of a file reaches the verdicts of the open file of the project that depends on it, with or without an
  /// include, and no verdict of the earlier version is kept.
  /// </summary>
  [Theory]
  [InlineData(true)]
  [InlineData(false)]
  public async Task AnEditOfAnotherFileChangesTheVerdictOfItsDependent(bool included) {
    // Every file of the project is verified on a change, not only the changed one.
    await SetUp(options => options.Set(ProjectManager.Verification, VerifyOnMode.ChangeProject));
    var directory = GetFreshTempPath();
    // The project file names both files: with either backend, an edit of a file of another project has no effect here.
    var project = "includes = [\"*.dfy\"]\n" + B3Project();
    var projectFile = CreateTestDocument(project, Path.Combine(directory, DafnyProject.FileName));
    await client.OpenDocumentAndWaitAsync(projectFile, CancellationToken);
    var library = CreateTestDocument("module Lib {\n  function F(): int { 1 }\n}\n", Path.Combine(directory, "lib.dfy"));
    await client.OpenDocumentAndWaitAsync(library, CancellationToken);
    var root = CreateTestDocument((included ? "include \"lib.dfy\"\n" : "\n") +
      "module Root {\n  import Lib\n  method M() { assert Lib.F() == 1; }\n  method Vacuous() { assert false; }\n}\n",
      Path.Combine(directory, "root.dfy"));
    await client.OpenDocumentAndWaitAsync(root, CancellationToken);
    async Task<int[]> Lines(PublishedVerificationStatus dependent) {
      // The version of the dependent does not change, so its new verdict is awaited first.
      bool IsFinished(FileVerificationStatus status) => status.Uri == root.Uri &&
        status.NamedVerifiables.Any(v => v.NameRange.Start.Line == 3 && v.Status == dependent) &&
        status.NamedVerifiables.Any(v => v.NameRange.Start.Line == 4 && v.Status == PublishedVerificationStatus.Error);
      while (!IsFinished(await verificationStatusReceiver.AwaitNextNotificationAsync(CancellationToken))) { }
      return (await Errors(root)).Select(e => {
        Assert.DoesNotContain("does not support", e.Message);
        return e.Range.Start.Line;
      }).Distinct().Order().ToArray();
    }

    // Only the vacuity control fails, then the dependent assertion too, and then again only the control.
    Assert.Equal([4], await Lines(PublishedVerificationStatus.Correct));
    ApplyChange(ref library, new Range(1, 22, 1, 23), "2");
    Assert.Equal([3, 4], await Lines(PublishedVerificationStatus.Error));
    ApplyChange(ref library, new Range(1, 22, 1, 23), "1");
    Assert.Equal([4], await Lines(PublishedVerificationStatus.Correct));
  }

  /// <summary>
  /// A B3 diagnostic carries the location of the declaration that it is about, as a native one does, and the editor's
  /// lookups work on the program of a B3 project.
  /// </summary>
  [Fact]
  public async Task ADiagnosticHasItsRelatedLocationsAndDefinitionsAreFound() {
    const string source = """
      function Double(x: int): int { 2 * x }
      method Callee(x: int)
        requires x > 0
      { }
      method Caller() {
        Callee(Double(0));
      }
      """;
    async Task<(Diagnostic Error, LocationOrLocationLink Definition, TextDocumentItem Document)> Results(string project) {
      var (_, document) = await Open(project, source);
      return (Assert.Single(await Errors(document)), (await RequestDefinition(document, new Position(5, 10))).Single(), document);
    }

    var b3 = await Results(B3Project());
    var related = b3.Error.RelatedInformation!.First();
    Assert.Equal(b3.Document.Uri, related.Location.Uri);
    Assert.Equal(2, related.Location.Range.Start.Line);
    Assert.Equal(new Range(0, 9, 0, 15), b3.Definition.Location!.Range);
    Assert.Equal(b3.Document.Uri, b3.Definition.Location.Uri);

    // Control: natively, the same program has the same error, related location and definition.
    var native = await Results(NativeProject);
    Assert.Equal(native.Error.Range, b3.Error.Range);
    Assert.Equal(native.Error.Message, b3.Error.Message);
    Assert.Equal(native.Error.RelatedInformation!.First().Location.Range, related.Location.Range);
    Assert.Equal(native.Definition.Location!.Range, b3.Definition.Location.Range);
  }

  [Fact]
  public async Task ChangingTheProjectBackendChangesTheVerdictSource() {
    var (project, document) = await Open(B3Project(), BackendWitness);
    AssertAny(await Errors(document), "The B3 backend does not support");

    Replace(ref project, NativeProject);
    ApplyChange(ref document, new Range(0, 0, 0, 0), "// native\n");
    Assert.Empty(await Errors(document));

    Replace(ref project, B3Project());
    ApplyChange(ref document, new Range(0, 0, 0, 0), "// b3\n");
    AssertAny(await Errors(document), "The B3 backend does not support");
  }

  [Fact]
  public async Task AnExplicitServerSelectionOverridesTheProjectFile() {
    // As on the command line of dafny verify: the server's explicit native selection overrides the project's b3.
    explicitServerOptions = [B3Options.VerificationBackend];
    await SetUp(null);
    // A failing method, so that the native verdict is published as a diagnostic: it is the only error.
    var (_, document) = await Open(B3Project(), BackendWitness + "method Failing() { assert false; }\n");
    var errors = await Errors(document);
    Assert.Single(errors);
    Assert.DoesNotContain("B3", errors[0].Message);
  }

  [Fact]
  public async Task TheDisabledFeaturesAreNamedAndCounterexamplesAreRefused() {
    var (project, document) = await Open(B3Project(), Mixed);
    await Errors(document);
    var warnings = await GetLastDiagnostics(project, DiagnosticSeverity.Warning, allowStale: true);
    AssertAny(warnings, "verification details on hover");
    var refusal = await Assert.ThrowsAnyAsync<Exception>(() => client.SendRequest(
      new CounterExampleParams { TextDocument = document.Uri.GetFileSystemPath() }, CancellationToken));
    Assert.Contains("counterexamples", refusal.Message);

    // The verification details of hover are those of native assertion batches; B3 publishes none.
    var hover = await client.RequestHover(new HoverParams {
      TextDocument = document.Uri, Position = new Position(2, 9)
    }, CancellationToken);
    Assert.DoesNotContain("Verification performance metrics", hover?.Contents.MarkupContent?.Value ?? "");
  }

  [Fact]
  public async Task ARejectedSelectionVerifiesNothing() {
    var (project, document) = await Open(B3Project(worker: false), "method M() { assert false; }");
    var errors = await GetLastDiagnostics(project, DiagnosticSeverity.Error, allowStale: true);
    AssertAny(errors, "requires --b3-worker");
    // No native fallback: the project's error stops its compilation before parsing, so nothing is verified.
    await AssertNoDiagnosticsAreComing(CancellationToken, document, DiagnosticSeverity.Error);

    // Control: natively, the same document fails.
    Replace(ref project, NativeProject);
    ApplyChange(ref document, new Range(0, 0, 0, 0), "// native\n");
    Assert.NotEmpty(await Errors(document));
  }

  [Fact]
  public async Task CancellingARunningB3SymbolLeavesItStale() {
    await SetUp(options => options.Set(ProjectManager.Verification, VerifyOnMode.Never));
    // Without its resource limit, the lemma keeps the worker busy until it is cancelled.
    var (_, document) = await Open(B3Project(), SlowToVerifyNoLimit);
    var methodHeader = new Position(0, 10);
    var range = new Range(0, 6, 0, 28);
    Assert.True(await client.RunSymbolVerification(new TextDocumentIdentifier(document.Uri), methodHeader, CancellationToken));
    await WaitForStatus(range, PublishedVerificationStatus.Running, CancellationToken);
    await client.CancelSymbolVerification(new TextDocumentIdentifier(document.Uri), methodHeader, CancellationToken);
    await WaitForStatus(range, PublishedVerificationStatus.Stale, CancellationToken);
    await AssertNoDiagnosticsAreComing(CancellationToken, document, DiagnosticSeverity.Error);
    Assert.DoesNotContain(verificationStatusReceiver.History, status => status.Uri == document.Uri &&
      status.NamedVerifiables.Any(v => v.Status == PublishedVerificationStatus.Error));
  }

  /// <summary>
  /// Issue 785: a verification requested while the cancelled one is still ending runs after it, and is not lost.
  /// The cancelled run is held inside the publication of its stale status, so that it cannot end before the test
  /// says so. The statuses are those of the compilation, in order, from the cancellation on.
  /// </summary>
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task AVerificationRequestedRightAfterACancellationIsNotLost(bool retireWhileQueued) {
    await SetUp(options => options.Set(ProjectManager.Verification, VerifyOnMode.Never));
    var (_, document) = await Open(B3Project(), SlowToVerifyNoLimit);
    var identifier = new TextDocumentIdentifier(document.Uri);
    var methodHeader = new Position(0, 10);
    var range = new Range(0, 6, 0, 28);
    Assert.True(await client.RunSymbolVerification(identifier, methodHeader, CancellationToken));
    await WaitForStatus(range, PublishedVerificationStatus.Running, CancellationToken);

    var statuses = Channel.CreateUnbounded<VerificationUpdate>();
    using var release = new ManualResetEventSlim();
    var held = 0;
    var compilation = (await Projects.GetProjectManager(identifier))!.Compilation;
    using var subscription = compilation.Updates.Subscribe(update => {
      if (update is not VerificationUpdate status) { return; }
      statuses.Writer.TryWrite(status);
      if (status.Status is VerificationWorkStale && Interlocked.Exchange(ref held, 1) == 0) {
        release.Wait(CancellationToken);
      }
    });
    async Task<VerificationUpdate> Next<TStatus>() where TStatus : VerificationWorkStatus {
      var next = await statuses.Reader.ReadAsync(CancellationToken);
      Assert.IsType<TStatus>(next.Status);
      return next;
    }

    try {
      await client.CancelSymbolVerification(identifier, methodHeader, CancellationToken);
      var work = (await Next<VerificationWorkStale>()).VerificationTask;
      Assert.True(await client.RunSymbolVerification(identifier, methodHeader, CancellationToken));
      await Next<VerificationWorkQueued>();
      if (retireWhileQueued) {
        // The edit retires the compilation: its queued run is cancelled and never starts.
        ApplyChange(ref document, new Range(0, 0, 0, 0), "// edited\n");
        await Next<VerificationWorkStale>();
        Assert.False(work.IsIdle);
        release.Set();
        while (!work.IsIdle) { await Task.Delay(10, CancellationToken); }
        Assert.False(statuses.Reader.TryRead(out _));
        return;
      }
      // Cancelling the queued verification leaves the symbol stale at once, and the next one is queued in turn.
      await client.CancelSymbolVerification(identifier, methodHeader, CancellationToken);
      await Next<VerificationWorkStale>();
      Assert.True(await client.RunSymbolVerification(identifier, methodHeader, CancellationToken));
      await Next<VerificationWorkQueued>();
      Assert.False(work.IsIdle);
      release.Set();
      await Next<VerificationWorkRunning>();
      await WaitForStatus(range, PublishedVerificationStatus.Running, CancellationToken);
      await client.CancelSymbolVerification(identifier, methodHeader, CancellationToken);
      await Next<VerificationWorkStale>();
      await WaitForStatus(range, PublishedVerificationStatus.Stale, CancellationToken);
    } finally {
      release.Set();
    }
  }

  [Fact]
  public async Task AProjectChangeRetiresTheRunningVerificationOfTheOtherBackend() {
    await SetUp(options => options.Set(ProjectManager.Verification, VerifyOnMode.Never));
    // A deadline well beyond the time the switch takes, even on a loaded host, and short enough that a run that is
    // not retired ends, and reports a timeout, while the test waits.
    var (project, document) = await Open(B3Project() + "verification-time-limit = 10\n", SlowToVerifyNoLimit);
    var methodHeader = new Position(0, 10);
    Assert.True(await client.RunSymbolVerification(new TextDocumentIdentifier(document.Uri), methodHeader, CancellationToken));
    await WaitForStatus(new Range(0, 6, 0, 28), PublishedVerificationStatus.Running, CancellationToken);

    var switched = verificationStatusReceiver.History.Count;
    Replace(ref project, NativeProject);
    await Task.Delay(TimeSpan.FromSeconds(16));
    // The superseded B3 run publishes no verdict: nothing is verified natively until it is asked.
    Assert.DoesNotContain(verificationStatusReceiver.History.Skip(switched), status => status.Uri == document.Uri &&
      status.NamedVerifiables.Any(v => v.Status >= PublishedVerificationStatus.Error));
    await AssertNoDiagnosticsAreComing(CancellationToken, document, DiagnosticSeverity.Error);
  }

  [Fact]
  public async Task SwitchingToB3ClearsTheNativeLineStatus() {
    await SetUp(options => options.Set(GutterIconAndHoverVerificationDetailsManager.LineVerificationStatus, true));
    var (project, document) = await Open(NativeProject, Mixed);
    await Errors(document);
    // Control: natively, the lines have a verification status.
    var native = await Gutter(document);
    Assert.Contains(native.PerLineStatus, status => status != LineVerificationStatus.Nothing);

    Replace(ref project, B3Project());
    ApplyChange(ref document, new Range(0, 0, 0, 0), "// b3\n");
    Assert.Equal(new[] { 3, 4 }, (await Errors(document)).Select(e => e.Range.Start.Line).Distinct().Order().ToArray());
    // B3 reports no line status: the gutter is cleared, and no native status remains.
    var b3 = await Gutter(document);
    Assert.All(b3.PerLineStatus, status => Assert.Equal(LineVerificationStatus.Nothing, status));
    var warnings = await GetLastDiagnostics(project, DiagnosticSeverity.Warning, allowStale: true);
    AssertAny(warnings, "(--notify-line-verification-status)");
  }

  private async Task<VerificationStatusGutter> Gutter(TextDocumentItem document) {
    while (true) {
      if (gutters.History.LastOrDefault(g => g.Uri == document.Uri) is { } last && last.Version == document.Version) {
        return last;
      }
      await gutters.AwaitNextNotificationAsync(CancellationToken);
    }
  }

  public B3LanguageServerTest(ITestOutputHelper output) : base(output) {
    gutters = new(logger);
  }
}

/// <summary>
/// A language server without the B3 backend, as a host that embeds only the native one: a project that selects
/// B3 is rejected, and never verified natively.
/// </summary>
public class NativeOnlyLanguageServerTest : ClientBasedLanguageServerTest {
  [Fact]
  public async Task AProjectThatSelectsB3IsRejected() {
    var directory = GetFreshTempPath();
    var project = CreateTestDocument("[options]\nverification-backend = \"b3\"\n", Path.Combine(directory, DafnyProject.FileName));
    await client.OpenDocumentAndWaitAsync(project, CancellationToken);
    var document = CreateTestDocument("method M() { assert false; }", Path.Combine(directory, "source.dfy"));
    await client.OpenDocumentAndWaitAsync(document, CancellationToken);
    var errors = await GetLastDiagnostics(project, DiagnosticSeverity.Error, allowStale: true);
    Assert.Contains(errors, d => d.Message.Contains("is not available in this language server"));
    await AssertNoDiagnosticsAreComing(CancellationToken, document, DiagnosticSeverity.Error);
  }

  public NativeOnlyLanguageServerTest(ITestOutputHelper output) : base(output) {
  }
}
