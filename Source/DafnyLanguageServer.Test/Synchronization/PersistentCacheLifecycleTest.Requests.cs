#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using Microsoft.Dafny.LanguageServer.Language;
using Microsoft.Dafny.LanguageServer.Language.Symbols;
using Microsoft.Dafny.LanguageServer.Workspace;
using Microsoft.Dafny.LanguageServer.Workspace.ChangeProcessors;
using Microsoft.Dafny.LanguageServer.Workspace.Notifications;
using Microsoft.Extensions.Logging.Abstractions;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using Xunit;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Synchronization;

public partial class PersistentCacheLifecycleTest {
  private static Task<IdeState> RequestEvent(IdeState state, ICompilationEvent update) =>
    state.UpdateState(((Program)state.ResolvedProgram!).Options, NullLogger.Instance, null!, null!, update);

  private async Task<(IdeState State, ICanVerify[] Owners)> RequestState() {
    await Start("", 1, verifyOn: VerifyOnMode.Never);
    var document = await CreateOpenAndWaitForResolve("lemma First() {}\nlemma Second() {}");
    var state = await (await Projects.GetProjectManager(document.Uri))!.GetStateAfterResolutionAsync();
    var owners = ((Program)state.ResolvedProgram!).Modules().SelectMany(m => m.TopLevelDecls)
      .OfType<TopLevelDeclWithMembers>().SelectMany(d => d.Members).OfType<Method>()
      .Cast<ICanVerify>().ToArray();
    Assert.Equal(2, owners.Length);
    return (state, owners);
  }

  private static VerificationException RequestError(VerificationRun run, IVerificationWork work, string message) =>
    new(run.Owner, work, new InvalidOperationException(message)) { Run = run };

  [Fact]
  public async Task SupersededRequestsCannotChangeIdeReports() {
    var (state, owners) = await RequestState();
    var owner = owners[0];
    var work = new RequestWork(owner, 0);
    var old = new VerificationRun(owner, [work]);
    var current = new VerificationRun(owner, [work]);
    state = await RequestEvent(state, new VerificationRunStarted(old));
    state = await RequestEvent(state, new VerificationRunStarted(current));
    foreach (var status in new VerificationWorkStatus[] {
      new VerificationWorkStale(), new VerificationWorkQueued(), new VerificationWorkRunning(),
      new VerificationWorkCompleted(new(VerificationOutcome.Verified)),
      new VerificationWorkCompleted(new(VerificationOutcome.Failed))
    }) {
      Assert.Same(state, await RequestEvent(state, new VerificationUpdate(new(), owner, work, status) { Run = old }));
    }
    Assert.Same(state, await RequestEvent(state, RequestError(old, work, "old request")));
    var accepted = await RequestEvent(state, RequestError(current, work, "current request"));
    Assert.Contains(accepted.GetAllDiagnostics(), d => d.Diagnostic.Message == "current request");
    Assert.DoesNotContain(accepted.GetAllDiagnostics(), d => d.Diagnostic.Message == "old request");
  }

  [Fact]
  public async Task RequestsSupersedeOnlySelectedPartsAndTheirOwnOwner() {
    var (state, owners) = await RequestState();
    var first = new RequestWork(owners[0], 0);
    var second = new RequestWork(owners[0], 1);
    var other = new RequestWork(owners[1], 0); // Same scope/part, distinct source owner.
    var old = new VerificationRun(owners[0], [first, second]);
    var current = new VerificationRun(owners[0], [first]);
    var independent = new VerificationRun(owners[1], [other]);
    state = await RequestEvent(state, new VerificationRunStarted(old));
    state = await RequestEvent(state, new VerificationRunStarted(independent));
    state = await RequestEvent(state, new VerificationRunStarted(current));
    state = await RequestEvent(state, new VerificationRunStarted(new(owners[0], [])));
    Assert.Same(state, await RequestEvent(state, RequestError(old, first, "superseded part")));
    state = await RequestEvent(state, RequestError(old, second, "disjoint part"));
    state = await RequestEvent(state, RequestError(independent, other, "independent owner"));
    state = await RequestEvent(state, RequestError(current, first, "current part"));
    var messages = state.GetAllDiagnostics().Select(d => d.Diagnostic.Message).ToArray();
    Assert.Contains("disjoint part", messages);
    Assert.Contains("independent owner", messages);
    Assert.Contains("current part", messages);
    Assert.DoesNotContain("superseded part", messages);
  }

  [Fact]
  public async Task UnregisteredForeignAndSubstitutedResponsesCannotChangeIdeReports() {
    var (state, owners) = await RequestState();
    var work = new RequestWork(owners[0], 0);
    var run = new VerificationRun(owners[0], [work]);
    Assert.Same(state, await RequestEvent(state, RequestError(run, work, "unregistered")));
    state = await RequestEvent(state, new VerificationRunStarted(run));
    foreach (var foreign in new[] { new RequestWork(owners[0], 0), new RequestWork(owners[0], 1), new RequestWork(owners[1], 0) }) {
      Assert.Same(state, await RequestEvent(state, RequestError(run, foreign, "foreign work")));
    }
    Assert.Same(state, await RequestEvent(state, new VerificationException(owners[1], work, new Exception("foreign owner")) { Run = run }));
    Assert.Same(state, await RequestEvent(state, new VerificationException(owners[0], work, new Exception("missing run"))));
    Assert.Same(state, await RequestEvent(state, new VerificationUpdate(new(), owners[0], work, new VerificationWorkRunning())));
    Assert.Same(state, await RequestEvent(state, new VerificationUpdate(new(), owners[1], work, new VerificationWorkRunning()) { Run = run }));
    Assert.Same(state, await RequestEvent(state, new VerificationUpdate(new(), owners[0], new RequestWork(owners[0], 0), new VerificationWorkRunning()) { Run = run }));
  }

  [Fact]
  public async Task DocumentMigrationForgetsRequestOwnership() {
    var (state, owners) = await RequestState();
    var work = new RequestWork(owners[0], 0);
    var run = new VerificationRun(owners[0], [work]);
    state = await RequestEvent(state, new VerificationRunStarted(run));
    var options = ((Program)state.ResolvedProgram!).Options;
    state = state.Migrate(options, new RequestMigrator(state.Uri), state.Version + 1, true);
    Assert.Same(state, await RequestEvent(state, RequestError(run, work, "before edit")));
  }

  [Theory]
  [InlineData(0)]
  [InlineData(1)]
  [InlineData(2)]
  public async Task CurrentNativeAndCachedReportsSurviveRequestCorrelation(int cacheMode) {
    var directory = GetFreshTempPath();
    Directory.CreateDirectory(directory);
    var file = Path.Combine(directory, "requests.dfy");
    const string source = "module Good { lemma {:isolate_assertions} L(x: int) { assert x == x; assert x + 0 == x; } }\nmodule Bad { lemma L() { assert false; } }";
    await File.WriteAllTextAsync(file, source);
    foreach (var phase in cacheMode == 0 ? new[] { "fresh" } : new[] { "cold", "warm" }) {
      await Start(cacheMode == 0 ? "" : Path.Combine(directory, "cache"), 1,
        verifyOn: VerifyOnMode.Never, ideReports: cacheMode == 2);
      var document = await CreateOpenAndWaitForResolve(source, file);
      var manager = (await Projects.GetProjectManager(document.Uri))!;
      var resolved = await manager.GetStateAfterResolutionAsync();
      var options = ((Program)resolved.ResolvedProgram!).Options;
      options.Set(CommonOptionBag.PersistentTranslation, cacheMode == 2);
      var solver = options.Get(BoogieOptionBag.SolverPath).FullName;
      options.Set(CommonOptionBag.VerificationCacheSolverDigest,
        new[] { Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(solver))).ToLowerInvariant() });
      var state = await Complete(document);
      Assert.Contains(state.GetAllDiagnostics(), d => d.Diagnostic.Severity == DiagnosticSeverity.Error);
      // Portable module reports retain failure diagnostics without eagerly reconstructing models.
      if (cacheMode != 2 || phase != "warm") { Assert.NotEmpty(state.Counterexamples); }
      if (cacheMode == 2 && phase == "warm") {
        Assert.True(Microsoft.Dafny.Caching.PersistentModuleCache.For(options)!.KeyHits > 0);
      }
      if (cacheMode == 1 && phase == "warm") {
        Assert.True(Session(state).Hits > 0, Session(state).LastBypassReason);
      }
      var tasks = state.CanVerifyStates.Values.SelectMany(f => f.Values).SelectMany(s => s.VerificationTasks.Values).ToArray();
      foreach (var task in tasks) {
        var work = task.Task;
        var owner = work.Source.CanVerify!;
        var old = new VerificationRun(owner, [work]);
        var current = new VerificationRun(owner, [work]);
        state = await RequestEvent(state, new VerificationRunStarted(old));
        state = await RequestEvent(state, new VerificationRunStarted(current));
        var trees = TreeFacts(state);
        var reports = ReportFacts(state);
        var models = state.Counterexamples;
        Assert.Same(state, await RequestEvent(state, new VerificationUpdate(new(), owner, work, task.RawStatus) { Run = old }));
        Assert.Equal(trees, TreeFacts(state));
        Assert.Equal(reports, ReportFacts(state));
        Assert.Same(models, state.Counterexamples);
        state = await RequestEvent(state, new VerificationUpdate(new(), owner, work, new VerificationWorkRunning()) { Run = current });
        state = await RequestEvent(state, new VerificationUpdate(new(), owner, work, task.RawStatus) { Run = current });
        var view = state.CanVerifyStates[owner.Origin.Uri][owner.NavigationRange.ToLspRange()]
          .VerificationTasks[Compilation.GetTaskName(work)];
        Assert.Equal(task.Status, view.Status);
        Assert.Equal(task.Diagnostics.Select(d => d.Message), view.Diagnostics.Select(d => d.Message));
      }
      Projects.Dispose();
      await client.Shutdown();
    }
    Directory.Delete(directory, true);
  }

  private sealed class RequestWork(ICanVerify owner, int part) : IVerificationWork {
    public VerificationSource Source => new(new("Shared", part), owner.Origin, owner.Origin) { CanVerify = owner };
    public VerificationWorkStatus CacheStatus => new VerificationWorkStale();
    public bool IsIdle => true;
    public IVerificationWork FromSeed(int seed) => this;
    public IObservable<VerificationWorkStatus>? TryRun() => throw new NotSupportedException();
    public void Cancel() { }
  }

  private sealed class RequestMigrator(Uri uri) : IMigrator {
    public Uri MigratedUri => uri;
    public VerificationTree RelocateVerificationTree(VerificationTree tree) => tree;
    public Range MigrateRange(Range range, bool isFullRange = false) => range;
    public IReadOnlyList<Diagnostic> MigrateDiagnostics(IReadOnlyList<Diagnostic> diagnostics) => diagnostics;
    public LegacySignatureAndCompletionTable MigrateSymbolTable(LegacySignatureAndCompletionTable table) => table;
  }
}
