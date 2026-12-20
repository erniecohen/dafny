using DafnyCore.Test.Resolver;
using Microsoft.Dafny;
using Microsoft.Dafny.Caching;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Verification;

/// <summary>
/// The persistent module cache keys a module by its native translation alone and stores native tasks and results.
/// Another backend's request for the same module has the same key, so it must neither read nor write the cache:
/// a stored native result would otherwise answer it, and its own results would answer native requests.
/// </summary>
[Collection("Cardinality resolution")]
public class PersistentCacheBackendTests {
  private const string Source = "module M { lemma Bad() { assert false; } }";

  [Fact]
  public async Task AnotherBackendNeverReadsOrWritesTheNativeCache() {
    var directory = Path.Combine(Path.GetTempPath(), "persistent-backend-" + Guid.NewGuid());
    ModuleTranslationCache.ProcessCache.Clear();
    try {
      var program = await ModuleTranslationCacheTests.Resolve(Source, refresh: true);
      program.Options.Set(CommonOptionBag.PersistentTranslation, true);
      program.Options.Set(CommonOptionBag.VerificationCache, directory);
      program.Options.Set(CommonOptionBag.VerificationLogFormat, Array.Empty<string>());
      var module = program.RawModules().Single(m => m.Name == "M");
      using var pipeline = new VerificationPreparationPipeline();

      // Positive control: a native request looks the module up and publishes its translation under the key.
      var native = new CountingBackend();
      await pipeline.PrepareAsync(new(false, program, null), module, false, () => native, default);
      var persistent = PersistentModuleCache.TryFor(program.Options)!;
      Assert.Equal(1, native.Preparations);
      Assert.Equal(1, persistent.TranslationPublications);
      var before = Counters(persistent);

      // The same module, under the same key, for another backend: the cache is not consulted and not written.
      var other = new CountingBackend();
      // As the language server and the CLI ask for it: through the request, which names its backend.
      var prepared = await pipeline.PrepareAsync(new(false, program, null), module,
        new VerificationPreparationRequest(false, () => other, Backend: VerificationBackendOptions.B3), default);
      Assert.True(prepared.Preparation.IsReady);
      Assert.Equal(1, other.Preparations);
      Assert.Equal(before, Counters(persistent));
    } finally {
      ModuleTranslationCache.ProcessCache.Clear();
      if (Directory.Exists(directory)) { Directory.Delete(directory, true); }
    }
  }

  private static (long, long, long, long, long) Counters(PersistentModuleCache cache) =>
    (cache.KeyHits, cache.GraphHits, cache.Misses, cache.TranslationPublications, cache.ManifestPublications);

  private sealed class CountingBackend : IVerificationBackend<Bpl.Program> {
    public int Preparations { get; private set; }

    public Task<VerificationPreparation> PrepareAsync(Bpl.Program input, CancellationToken cancellationToken) {
      Preparations++;
      return Task.FromResult(VerificationPreparation.Ready([]));
    }
  }
}
