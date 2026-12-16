using System.Text.Json;
using Microsoft.Boogie;
using Microsoft.Dafny;
using Microsoft.Dafny.Caching;
using VC;

namespace DafnyCore.Test.Verification;

public class WideResourceCountTests {
  [Theory]
  [InlineData(-1L)] // Preserve the native unavailable-statistic sentinel too.
  [InlineData(123L)]
  [InlineData(2_147_483_648L)]
  [InlineData(6_442_450_941L)]
  public void NativeMetricsAndConsoleCopiesKeepTheExactBatchCount(long count) {
    var native = new VerificationRunResult(1, 0, DateTime.UnixEpoch, SolverOutcome.Valid,
      TimeSpan.Zero, 0, [], [], [], count, null, []);
    var work = Assert.IsType<VerificationWorkCompleted>(BoogieVerificationWork.ConvertStatus(new Completed(native)));
    Assert.Equal(count, work.Result.Metrics!.ResourceCount);
    Assert.Same(native, BoogieVerificationReporting.GetResult(work.Result));
    Assert.Equal(count, DafnyConsolePrinter.DistillVCResult(native).ResourceCount);
  }

  [Theory]
  [InlineData(123L)]
  [InlineData(2_147_483_648L)]
  [InlineData(6_442_450_941L)]
  public void StoredModuleBatchCountsRoundTripWithoutNarrowing(long count) {
    var symbol = new PersistentModuleCache.SymbolEntry("Method", "M", "source", 0, 0, 0, 0);
    var entry = new PersistentModuleCache.TaskEntry(symbol, false, "M (correctness)", 0, 0, true,
      1, 0, count, 0, 0, null);
    var json = JsonSerializer.Serialize(entry);
    Assert.Equal(count, JsonDocument.Parse(json).RootElement.GetProperty("ResourceCount").GetInt64());
    var restored = JsonSerializer.Deserialize<PersistentModuleCache.TaskEntry>(json)!;
    Assert.Equal(count, restored.ResourceCount);
    // Supply an explicit token: replay of an empty batch does not need declaration metadata.
    var task = new PersistentModuleCache.PersistedTask(null!, null!, restored, [], Microsoft.Boogie.Token.NoToken);
    Assert.Null(task.TryRun());
    var result = Assert.IsType<Completed>(task.CacheStatus).Result;
    Assert.Equal(count, result.ResourceCount);
    var work = Assert.IsType<VerificationWorkCompleted>(new BoogieVerificationWork(task).CacheStatus);
    Assert.Equal(count, work.Result.Metrics!.ResourceCount);
  }

  [Fact]
  public void OldModuleBatchEntriesRemainReadable() {
    // The old entry writes an ordinary JSON integer; the schema and field name are unchanged.
    const string oldEntry = """
      {"Symbol":{"Type":"Method","Name":"M","File":"source","StartLine":0,"StartColumn":0,"EndLine":0,"EndColumn":0},
       "Reverified":false,"ScopeId":"M","Split":0,"Seed":0,"Scheduled":true,"VcNum":1,
       "MaxCounterExamples":0,"ResourceCount":2147483647,"Asserts":0,"RunTimeTicks":0,"ExecutionKey":null}
      """;
    var entry = JsonSerializer.Deserialize<PersistentModuleCache.TaskEntry>(oldEntry)!;
    Assert.Equal(int.MaxValue, entry.ResourceCount);
    Assert.Contains("\"ResourceCount\":2147483647", JsonSerializer.Serialize(entry));
    var task = new PersistentModuleCache.PersistedTask(null!, null!, entry, [], Microsoft.Boogie.Token.NoToken);
    Assert.Equal(int.MaxValue, Assert.IsType<Completed>(task.CacheStatus).Result.ResourceCount);
  }
}
