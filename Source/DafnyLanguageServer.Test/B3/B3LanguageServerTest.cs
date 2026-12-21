using System;
using System.IO;
using System.Linq;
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
