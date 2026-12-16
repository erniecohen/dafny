using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Microsoft.Dafny.Caching;
using Microsoft.Dafny.LanguageServer.Workspace;
using Microsoft.Dafny.LanguageServer.Workspace.Notifications;
using Microsoft.Extensions.Logging.Abstractions;
using Xunit;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Synchronization;

public partial class PersistentCacheLifecycleTest {
  [Fact]
  public async Task LargeResourceTotalsSurviveLiveAndCachedIdeReports() {
    var directory = GetFreshTempPath();
    Directory.CreateDirectory(directory);
    var file = Path.Combine(directory, "resources.dfy");
    const string source = "module Resources { lemma {:isolate_assertions} Large(x: int) { assert x == x; assert x + 0 == x; } }";
    await File.WriteAllTextAsync(file, source);
    var cache = Path.Combine(directory, "cache");
    foreach (var phase in new[] { "fresh", "cold", "warm" }) {
      await Start(phase == "fresh" ? "" : cache, 1, ideReports: phase != "fresh",
        verifyOn: VerifyOnMode.Never);
      var document = await CreateOpenAndWaitForResolve(source, file);
      var manager = (await Projects.GetProjectManager(document.Uri))!;
      var resolved = await manager.GetStateAfterResolutionAsync();
      var options = ((Program)resolved.ResolvedProgram!).Options;
      // Use the configured image, without assuming a platform-specific digest.
      var solver = options.Get(BoogieOptionBag.SolverPath).FullName;
      options.Set(CommonOptionBag.VerificationCacheSolverDigest,
        new[] { Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(solver))).ToLowerInvariant() });
      var state = await CompleteReports(document, phase);
      if (phase == "cold") {
        Assert.True(PersistentModuleCache.For(options)!.ManifestPublications > 0);
      }
      if (phase == "warm") {
        var persistent = PersistentModuleCache.For(options)!;
        Assert.True(persistent.KeyHits > 0, persistent.LastBypassReason);
        Assert.Equal(0, Session(state).SolverStarts);
      }

      // First obtain genuine native or replayed tasks. Only the display statistics
      // passed to the reporting boundary are replaced; no synthetic proof is cached.
      var group = state.CanVerifyStates.Values.SelectMany(f => f.Values)
        .SelectMany(s => s.VerificationTasks.Values).GroupBy(t => t.Task.Source.Id.Scope)
        .First(g => g.Count() >= 2).Select(task => {
          var completed = (VerificationWorkCompleted)task.RawStatus;
          var native = BoogieVerificationReporting.GetResult(completed.Result);
          return task with {
            RawStatus = new VerificationWorkCompleted(completed.Result with {
              Payload = new BoogieVerificationResult(native with { ResourceCount = 3L * int.MaxValue })
            })
          };
        }).ToList();
      foreach (var tree in state.VerificationTrees.Values) {
        tree.Visit(node => node.ResourceCount = 0);
      }
      var last = group.Last();
      var canVerify = last.Task.Source.CanVerify!;
      var update = new VerificationUpdate(null!, canVerify, last.Task, last.RawStatus);
      var report = typeof(IdeState).GetMethod("UpdateGutterIconTrees", BindingFlags.Instance | BindingFlags.NonPublic)!;
      report.Invoke(state, new object[] { NullLogger.Instance, update, group });
      var expected = 3L * group.Count * int.MaxValue;
      var implementations = state.VerificationTrees.Values.SelectMany(t => t.Children)
        .SelectMany(t => t.Children).OfType<ImplementationVerificationTree>().ToList();
      Assert.Equal(expected, implementations.Sum(i => i.ResourceCount));
      Assert.Equal(expected, state.VerificationTrees.Values.SelectMany(t => t.Children).Sum(t => t.ResourceCount));
      Assert.Equal(phase == "warm", VerificationTaskFacts.IdeReport(BoogieVerificationReporting.GetTask(last.Task)) != null);
      Projects.Dispose();
      await client.Shutdown();
    }
    Directory.Delete(directory, true);
  }
}
