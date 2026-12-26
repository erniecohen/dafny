#nullable enable
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Threading.Tasks;
using Microsoft.Dafny;
using Microsoft.VisualStudio.TestPlatform.Extensions.TrxLogger;
using Microsoft.VisualStudio.TestPlatform.ObjectModel;
using Microsoft.VisualStudio.TestPlatform.ObjectModel.Client;
using Microsoft.VisualStudio.TestPlatform.ObjectModel.Logging;

namespace DafnyB3.Backend;

/// <summary>Writes one run-wide log per configuration from the same results used by the CLI summary.</summary>
internal sealed class B3VerificationLogger {
  internal sealed record Row(string Name, string Source, int Line, int Column, string Outcome,
    TimeSpan? RunTime, long? ResourceCount, string Backend) {
    [JsonIgnore]
    public DateTimeOffset? StartTime { get; init; }
    public int? RandomSeed => null;
    public object? VcResults => null;
    [JsonIgnore]
    public string Location => $"{Source}({Line},{Column})";
  }

  private readonly List<Row> rows = [];
  private readonly IReadOnlyList<(string Format, string? Path)> configurations;
  private readonly IDafnyOutputWriter output;
  private readonly DafnyOptions options;

  public B3VerificationLogger(DafnyOptions options) {
    this.options = options;
    output = options.OutputWriter;
    configurations = Configurations(options).ToList();
  }

  /// <summary>
  /// Why the requested logs cannot be written, or null: an unknown format or key, an empty name, a file that exists, a
  /// directory that does not, or two logs in one file. The gate asks before anything is verified. Nothing is created
  /// here, so <see cref="Finish"/> still creates each file exclusively.
  /// </summary>
  public static string? ConfigurationConflict(DafnyOptions options) {
    try {
      var paths = new HashSet<string>(StringComparer.Ordinal);
      foreach (var (_, configuredPath) in Configurations(options)) {
        if (configuredPath == null) {
          continue;
        }
        var path = Path.GetFullPath(configuredPath);
        if (File.Exists(path) || Directory.Exists(path)) {
          return $"the B3 verification log '{configuredPath}' already exists, and is never overwritten";
        }
        if (!Directory.Exists(Path.GetDirectoryName(path))) {
          return $"the directory of the B3 verification log '{configuredPath}' does not exist";
        }
        if (!paths.Add(path)) {
          return $"two B3 verification logs have the same file '{configuredPath}'";
        }
      }
      return null;
    } catch (ArgumentException error) {
      return error.Message;
    }
  }

  private static IEnumerable<(string Format, string? Path)> Configurations(DafnyOptions options) {
    foreach (var configuration in options.Get(CommonOptionBag.VerificationLogFormat)) {
      VerificationResultLogger.ParseParametersAndLoggerName(configuration, out var parameters, out var format);
      if (format is not ("csv" or "trx" or "json" or "text") ||
          parameters.Keys.Any(key => key is not ("TestRunDirectory" or "LogFileName"))) {
        throw new ArgumentException($"unsupported B3 verification logger config: {configuration}");
      }
      parameters.TryGetValue("LogFileName", out var path);
      if (path == "") {
        throw new ArgumentException("B3 verification LogFileName must be nonempty");
      }
      yield return (format, path);
    }
  }

  /// <summary>The logs of a compiling command's B3 verification. False, after an error, when one cannot be written.</summary>
  public static async Task<bool> TryWrite(DafnyOptions options, IEnumerable<VerificationWorkItemResult> results) {
    try {
      var logger = new B3VerificationLogger(options);
      foreach (var result in results) {
        logger.Report(result);
      }
      await logger.Finish();
      return true;
    } catch (Exception error) when (error is ArgumentException or IOException or UnauthorizedAccessException) {
      await options.OutputWriter.Status($"*** Error: {error.Message}");
      return false;
    }
  }

  public void Report(VerificationWorkItemResult work) => rows.Add(ToRow(work));

  internal static Row ToRow(VerificationWorkItemResult work) {
    var source = work.Task.Source;
    var token = source.ScopeOrigin;
    var result = work.Result;
    var b3 = result.Payload as B3VerificationResult;
    var outcome = b3?.StructuredOutcome ?? result.Outcome;
    return new Row(source.Id.Scope, token.Uri.LocalPath, token.line, token.col, outcome.ToString(),
      result.Metrics?.RunTime, result.Metrics?.ResourceCount, VerificationBackendOptions.B3) { StartTime = b3?.StartTime };
  }

  internal static Row ToRow(DafnyConsolePrinter.ConsoleLogEntry entry) {
    var (implementation, result) = entry;
    var token = BoogieGenerator.ToDafnyToken(implementation.Tok);
    // Boogie's totals can be zero when it received no resource count from a prover.
    return new Row(implementation.Name, token.Uri.LocalPath, token.line, token.col, result.Outcome.ToString(),
      result.RunTime, result.ResourceCount > 0 ? result.ResourceCount : null, VerificationBackendOptions.Native);
  }

  public async Task Finish() {
    // The run's project dependencies were built before its own verification; their implementations are logged too.
    rows.AddRange(B3Dependencies.DependencyResults(options));
    var ordered = rows.OrderBy(row => row.Source, StringComparer.Ordinal).ThenBy(row => row.Line)
      .ThenBy(row => row.Column).ThenBy(row => row.Name, StringComparer.Ordinal).ToList();
    var labelTextRows = options.Invocation?.UsesB3 != false;
    foreach (var (format, configuredPath) in configurations) {
      if (configuredPath == null && format is "text" or "json") {
        using var writer = output.StatusWriter();
        await Write(writer, format, ordered, labelTextRows);
        continue;
      }

      var path = Path.GetFullPath(configuredPath ?? Path.Combine(Constants.DefaultResultsDirectory, $"b3-{Guid.NewGuid():N}.{format}"));
      if (configuredPath == null) {
        Directory.CreateDirectory(Path.GetDirectoryName(path)!);
      }

      // Exclusive creation also protects user-named files across simultaneous CLI runs.
      using (var stream = File.Open(path, FileMode.CreateNew)) {
        if (format != "trx") {
          using var writer = new StreamWriter(stream);
          await Write(writer, format, ordered, labelTextRows);
        }
      }
      if (format == "trx") {
        WriteTrx(path, ordered);
        if (new FileInfo(path).Length == 0) {
          throw new IOException($"Could not write B3 verification log {path}");
        }
      } else {
        await output.Status("Results File: " + path);
      }
    }
  }

  private static Task Write(TextWriter writer, string format, IReadOnlyList<Row> ordered, bool labelTextRows) {
    if (format == "json") {
      return writer.WriteLineAsync(JsonSerializer.Serialize(new { backend = "b3", verificationResults = ordered },
        new JsonSerializerOptions { PropertyNamingPolicy = JsonNamingPolicy.CamelCase, WriteIndented = true }));
    }
    if (format == "csv") {
      writer.WriteLine("TestResult.DisplayName,TestResult.Outcome,TestResult.Duration,TestResult.ResourceCount,RandomSeed,Backend,Source,Line,Column");
    }
    foreach (var row in ordered) {
      var resource = row.ResourceCount?.ToString(CultureInfo.InvariantCulture) ?? "unavailable";
      var duration = row.RunTime?.ToString("c", CultureInfo.InvariantCulture) ?? "unavailable";
      var location = labelTextRows ? $"{row.Backend}, {row.Location}" : row.Location;
      writer.WriteLine(format == "csv"
        ? FormattableString.Invariant($"{Csv(row.Name)},{row.Outcome},{duration},{resource},unavailable,{row.Backend},{Csv(row.Source)},{row.Line},{row.Column}")
        : $"{row.Name} [{location}]: {row.Outcome}, duration {duration}, resource count {resource}");
    }
    return writer.FlushAsync();
  }

  private static string Csv(string field) => "\"" + field.Replace("\"", "\"\"") + "\"";

  private static void WriteTrx(string path, IReadOnlyList<Row> ordered) {
    using var events = new LocalTestLoggerEvents();
    events.EnableEvents();
    new TrxLogger().Initialize(events, new Dictionary<string, string> {
      ["TestRunDirectory"] = Path.GetDirectoryName(path)!,
      ["LogFileName"] = Path.GetFileName(path)
    });
    foreach (var row in ordered) {
      var testcase = new TestCase(row.Name, new Uri($"executor://dafnyverifier/{row.Backend}"), row.Source) {
        DisplayName = row.Name, CodeFilePath = row.Source, LineNumber = row.Line
      };
      var passed = row.Outcome is nameof(VerificationOutcome.Verified) or nameof(VC.VcOutcome.Correct);
      var test = new TestResult(testcase) {
        DisplayName = row.Name,
        Outcome = passed ? TestOutcome.Passed : TestOutcome.Failed,
        ErrorMessage = passed ? null : row.Outcome
      };
      if (row.RunTime is { } duration) {
        test.Duration = duration;
        if (row.StartTime is { } startTime) {
          test.StartTime = startTime;
          test.EndTime = startTime + duration;
        }
      }
      // TRX serializes the messages, but omits custom TestResult properties.
      test.Messages.Add(new TestResultMessage(TestResultMessage.StandardOutCategory,
        $"Backend: {row.Backend}\nSource: {row.Location}\nOutcome: {row.Outcome}\n" +
        $"ResourceCount: {row.ResourceCount?.ToString(CultureInfo.InvariantCulture) ?? "unavailable"}\n" +
        "RandomSeed: unavailable\nAssertionBatch: unavailable"));
      events.RaiseTestResult(new TestResultEventArgs(test));
    }
    events.RaiseTestRunComplete(new TestRunCompleteEventArgs(new TestRunStatistics(), false, false, null, null, TimeSpan.Zero));
  }
}
