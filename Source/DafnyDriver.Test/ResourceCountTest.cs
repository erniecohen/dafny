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
  private static VerificationScopeResult Scope(long count, SolverOutcome outcome = SolverOutcome.Valid) =>
    new(new VerificationScope("Large", new Microsoft.Dafny.Token(1, 1) { Uri = new Uri("file:///resources.dfy") }),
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
  [InlineData(6_442_450_941L)]
  public async Task JsonReportsTheFullTotalAndUnchangedBatchCounts(long perSplit) {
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
      Assert.All(batches, batch => Assert.Equal(perSplit, batch.GetProperty("resourceCount").GetInt64()));
      Assert.DoesNotContain("-", scope.GetProperty("resourceCount").GetRawText());
    } finally { File.Delete(path); }
  }

  [Theory]
  [InlineData(123)]
  [InlineData(int.MaxValue)]
  [InlineData(6_442_450_941L)]
  public void TextReportsTheFullTotalAndUnchangedBatchCounts(long perSplit) {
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

  [Fact]
  public async Task CliSummaryDoesNotNarrowNeutralPerBatchResources() {
    const long count = 3L * int.MaxValue;
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(VerifyCommand.PerformanceStatisticsOption, 1);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = VerifyCommand.ReportVerificationSummary(compilation, results);
      var work = WorkResults(Scope(123)).Select(r => r with {
        Result = r.Result with { Metrics = new VerificationMetrics(count, TimeSpan.Zero) }
      }).ToList();
      results.OnNext(new CanVerifyResult(null!, work));
      results.OnCompleted();
      await report;
      Assert.Contains($"Total resources used is {3 * count}", output.ToString());
      Assert.Contains($"Max resources used by VC is {count}", output.ToString());
    } finally { compilation.Compilation.Dispose(); }
  }

  [Theory]
  [InlineData(123L)]
  [InlineData(6_442_450_941L)]
  public void CsvRetainsTheExactBatchCountAndSmallCountBytes(long count) {
    var path = Path.GetTempFileName();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    var logger = new CSVTestLogger(options.OutputWriter);
    using var events = new LocalTestLoggerEvents();
    try {
      logger.Initialize(events, new Dictionary<string, string> { ["LogFileName"] = path });
      void Raise(string method, object? argument = null) => typeof(LocalTestLoggerEvents)
        .GetMethod(method, BindingFlags.Instance | BindingFlags.NonPublic)!
        .Invoke(events, argument == null ? [] : [argument]);
      Raise("EnableEvents");
      var scope = Scope(count);
      var result = VerificationResultLogger.VerificationToTestResults(
        scope with { Results = scope.Results.Take(1).ToList() }).Single();
      Assert.IsType<long>(result.GetPropertyValue(VerificationResultLogger.ResourceCountProperty));
      Assert.Equal(count, result.GetPropertyValue(VerificationResultLogger.ResourceCountProperty));
      Raise("RaiseTestResult", new Microsoft.VisualStudio.TestPlatform.ObjectModel.Logging.TestResultEventArgs(result));
      Raise("RaiseTestRunComplete", new Microsoft.VisualStudio.TestPlatform.ObjectModel.Client.TestRunCompleteEventArgs(
        new Microsoft.VisualStudio.TestPlatform.ObjectModel.Client.TestRunStatistics(), false, false, null, null, TimeSpan.Zero));
      var expected = "TestResult.DisplayName,TestResult.Outcome,TestResult.Duration,TestResult.ResourceCount,RandomSeed" + Environment.NewLine +
        $"Large,Passed,00:00:00,{count},0" + Environment.NewLine;
      Assert.Equal(System.Text.Encoding.UTF8.GetBytes(expected), File.ReadAllBytes(path));
    } finally {
      (typeof(CSVTestLogger).GetField("writer", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(logger) as IDisposable)?.Dispose();
      File.Delete(path);
    }
  }

  [Fact]
  public async Task SmallCliSummaryBytesAreUnchanged() {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(VerifyCommand.PerformanceStatisticsOption, 1);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = VerifyCommand.ReportVerificationSummary(compilation, results);
      results.OnNext(new CanVerifyResult(null!, WorkResults(Scope(123))));
      results.OnCompleted();
      await report;
      Assert.Equal("Total resources used is 369" + Environment.NewLine +
        "Max resources used by VC is 123" + Environment.NewLine, output.ToString());
    } finally { compilation.Compilation.Dispose(); }
  }
  private sealed class ResourceTask(string name) : IVerificationTask {
    public Microsoft.Boogie.IToken Token => new Microsoft.Dafny.Token(1, 1) { Uri = new Uri($"file:///{name}.dfy") };
    public Microsoft.Boogie.IToken ScopeToken => Token;
    public string ScopeId => name;
    public ManualSplit Split => throw new NotSupportedException();
    public IVerificationStatus CacheStatus => new Stale();
    public bool IsIdle => true;
    public IVerificationTask FromSeed(int seed) => this;
    public IObservable<IVerificationStatus>? TryRun() => null;
    public void Cancel() { }
  }

  [Fact]
  public async Task ComplexityRanksWideBatchCountsWithoutNarrowing() {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    var command = typeof(VerifyCommand).Assembly.GetType("Microsoft.Dafny.MeasureComplexityCommand")!;
    var top = (Option<uint>)command.GetField("TopX", BindingFlags.NonPublic | BindingFlags.Static)!.GetValue(null)!;
    options.Set(top, 2U);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = (Task)command.GetMethod("ReportResourceSummary")!.Invoke(null, new object[] { compilation, results })!;
      var counts = new[] { 6_442_450_941L, 123L, 8_589_934_592L };
      var scope = Scope(0);
      var native = scope.Results.Select((r, i) => new VerificationTaskResult(
        new ResourceTask($"Resource{i}"), r.Result with { ResourceCount = counts[i] })).ToList();
      results.OnNext(new CanVerifyResult(null!, WorkResults(scope with { Results = native })));
      results.OnCompleted();
      await report;
      var lines = output.ToString().Split(Environment.NewLine, StringSplitOptions.RemoveEmptyEntries);
      Assert.Equal(4, lines.Length);
      Assert.EndsWith(": 8589934592", lines[2]);
      Assert.EndsWith(": 6442450941", lines[3]);
    } finally { compilation.Compilation.Dispose(); }
  }

  [Fact]
  public async Task LegacyJsonPreservesWideBatchCopies() {
    const long count = 6_442_450_941L;
    var path = Path.GetTempFileName();
    try {
      var batch = DafnyConsolePrinter.DistillVCResult(Scope(count).Results[0].Result);
      Assert.Equal(count, LegacyJsonVerificationLogger.VCResultLogEntryToPartialVerificationRunResult(batch).Result.ResourceCount);
      await using (var logger = new LegacyJsonVerificationLogger(null!, null!)) {
        logger.Initialize(new() { ["LogFileName"] = path });
        logger.LogResults([new DafnyConsolePrinter.ConsoleLogEntry(
          new DafnyConsolePrinter.ImplementationLogEntry("Large", Microsoft.Boogie.Token.NoToken),
          new DafnyConsolePrinter.VerificationResultLogEntry(VcOutcome.Correct, TimeSpan.Zero, count, [batch], []))]);
      }
      using var json = JsonDocument.Parse(await File.ReadAllTextAsync(path));
      var result = json.RootElement.GetProperty("verificationResults")[0];
      Assert.Equal(count, result.GetProperty("resourceCount").GetInt64());
      Assert.Equal(count, result.GetProperty("vcResults")[0].GetProperty("resourceCount").GetInt64());
    } finally { File.Delete(path); }
  }
  [Fact]
  public async Task CliRoundingDoesNotOverflowAtThe64BitBoundary() {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(VerifyCommand.PerformanceStatisticsOption, 1000);
    var compilation = CliCompilation.Create(options);
    try {
      using var results = new Subject<CanVerifyResult>();
      var report = VerifyCommand.ReportVerificationSummary(compilation, results);
      var work = WorkResults(Scope(0)).Take(1).Select(r => r with {
        Result = r.Result with { Metrics = new VerificationMetrics(long.MaxValue, TimeSpan.Zero) }
      }).ToList();
      results.OnNext(new CanVerifyResult(null!, work));
      results.OnCompleted();
      await report;
      Assert.Equal("Total resources used is 9223372036854776000" + Environment.NewLine +
        "Max resources used by VC is 9223372036854776000" + Environment.NewLine, output.ToString());
    } finally { compilation.Compilation.Dispose(); }
  }
}
