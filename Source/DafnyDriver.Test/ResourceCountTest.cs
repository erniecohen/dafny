using System.Text.Json;
using System.CommandLine;
using System.Reflection;
using System.Reactive.Subjects;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using Microsoft.Dafny;
using VC;

namespace DafnyDriver.Test;

public class ResourceCountTest {
  private static VerificationScopeResult Scope(int count, SolverOutcome outcome = SolverOutcome.Valid) =>
    new(new VerificationScope("Large", Microsoft.Boogie.Token.NoToken),
      Enumerable.Range(1, 3).Select(i => new VerificationTaskResult(null!,
        new VerificationRunResult(i, 0, DateTime.UnixEpoch, outcome, TimeSpan.Zero, 0,
          [], [], [], count, null, []))).ToList());

  // The CLI summaries read the backend-neutral work results; keep the native evidence as the payload.
  private static IReadOnlyList<VerificationWorkItemResult> WorkResults(VerificationScopeResult scope) =>
    scope.Results.Select(r => new VerificationWorkItemResult(new BoogieVerificationWork(r.Task),
      new VerificationWorkResult(
        r.Result.Outcome == SolverOutcome.Valid ? VerificationOutcome.Verified : VerificationOutcome.Failed,
        null, new VerificationMetrics(r.Result.ResourceCount, r.Result.RunTime),
        new BoogieVerificationResult(r.Result, r.Task)))).ToList();

  [Theory]
  [InlineData(123)]
  [InlineData(int.MaxValue)]
  public async Task JsonReportsTheFullTotalAndUnchangedBatchCounts(int perSplit) {
    var path = Path.GetTempFileName();
    try {
      var logger = new JsonVerificationLogger(null!, null!);
      logger.Initialize(new() { ["LogFileName"] = path });
      logger.LogScopeResults(Scope(perSplit));
      await logger.Flush();
      using var json = JsonDocument.Parse(await File.ReadAllTextAsync(path));
      var scope = json.RootElement.GetProperty("verificationResults")[0];
      Assert.Equal(3L * perSplit, scope.GetProperty("resourceCount").GetInt64());
      Assert.Equal("Correct", scope.GetProperty("outcome").GetString());
      var batches = scope.GetProperty("vcResults").EnumerateArray().ToList();
      Assert.Equal(3, batches.Count);
      Assert.All(batches, batch => Assert.Equal(perSplit, batch.GetProperty("resourceCount").GetInt32()));
      Assert.DoesNotContain("-", scope.GetProperty("resourceCount").GetRawText());
    } finally { File.Delete(path); }
  }

  [Theory]
  [InlineData(123)]
  [InlineData(int.MaxValue)]
  public void TextReportsTheFullTotalAndUnchangedBatchCounts(int perSplit) {
    var output = new StringWriter();
    TextVerificationLogger.LogResults(null!, output, Scope(perSplit));
    Assert.Contains($"  Overall resource count: {3L * perSplit}", output.ToString());
    Assert.Contains($"  Maximum assertion batch resource count: {perSplit}", output.ToString());
    Assert.Contains("  Overall outcome: Correct", output.ToString());
  }

  [Fact]
  public async Task LargeTotalsDoNotHideInvalidOutcomes() {
    var scope = Scope(int.MaxValue, SolverOutcome.Invalid);
    var output = new StringWriter();
    TextVerificationLogger.LogResults(null!, output, scope);
    Assert.Contains("  Overall outcome: Errors", output.ToString());
    var path = Path.GetTempFileName();
    try {
      var logger = new JsonVerificationLogger(null!, null!);
      logger.Initialize(new() { ["LogFileName"] = path });
      logger.LogScopeResults(scope);
      await logger.Flush();
      using var json = JsonDocument.Parse(await File.ReadAllTextAsync(path));
      Assert.Equal("Errors", json.RootElement.GetProperty("verificationResults")[0].GetProperty("outcome").GetString());
    } finally { File.Delete(path); }
  }

  [Fact]
  public void ConsoleLogEntryStoresA64BitImplementationTotal() {
    var entry = new DafnyConsolePrinter.VerificationResultLogEntry(VcOutcome.Correct,
      TimeSpan.Zero, 3L * int.MaxValue, [], []);
    Assert.Equal(6_442_450_941L, entry.ResourceCount);
    var native = new ImplementationRunResult(null) { ResourceCount = int.MaxValue, RunResults = [] };
    // Exercise the largest supported value on both the old and new dependency.
    var property = typeof(ImplementationRunResult).GetProperty("ResourceCount")!;
    var total = property.PropertyType == typeof(long) ? 3L * int.MaxValue : int.MaxValue;
    property.SetValue(native, Convert.ChangeType(total, property.PropertyType));
    Assert.Equal(total, DafnyConsolePrinter.DistillVerificationResult(native).ResourceCount);
  }

  [Theory]
  [InlineData(1, 6_442_450_941L, 2_147_483_647L)]
  [InlineData(1000, 6_442_451_000L, 2_147_484_000L)]
  public async Task CliSummaryAndRoundingUseTheFullTotal(int divisor, long expected, long maximum) {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(VerifyCommand.PerformanceStatisticsOption, divisor);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = VerifyCommand.ReportVerificationSummary(compilation, results);
      results.OnNext(new CanVerifyResult(null!, WorkResults(Scope(int.MaxValue))));
      results.OnCompleted();
      await report;
      Assert.Contains($"Total resources used is {expected}", output.ToString());
      Assert.Contains($"Max resources used by VC is {maximum}", output.ToString());
    } finally { compilation.Compilation.Dispose(); }
  }

  [Fact]
  public async Task ComplexitySummaryUsesTheFullTotal() {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    var command = typeof(VerifyCommand).Assembly.GetType("Microsoft.Dafny.MeasureComplexityCommand")!;
    var top = (Option<uint>)command.GetField("TopX", BindingFlags.NonPublic | BindingFlags.Static)!.GetValue(null)!;
    options.Set(top, 0U);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = (Task)command.GetMethod("ReportResourceSummary")!.Invoke(null, new object[] { compilation, results })!;
      results.OnNext(new CanVerifyResult(null!, WorkResults(Scope(int.MaxValue))));
      results.OnCompleted();
      await report;
      Assert.Contains("The total consumed resources are 6442450941", output.ToString());
    } finally { compilation.Compilation.Dispose(); }
  }
}
