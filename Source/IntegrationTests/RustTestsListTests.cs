using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using TestDafny;
using Xunit;
using Xunit.Abstractions;
using XUnitExtensions.Lit;

namespace IntegrationTests;

/// <summary>
/// Issue 1126: %testDafnyForEachCompiler ignored failures and wrong output of the Rust backend.
/// These tests run TestDafny with a stand-in for dafny, so they need neither cargo nor Rust.
/// </summary>
public class RustTestsListTests : IDisposable {
  private const string RequiredOption = "--enforce-determinism";
  private const string AddNote = "add this test to rust-tests.txt";

  private readonly ITestOutputHelper output;
  private readonly string root = Directory.CreateTempSubdirectory("rust-tests-").FullName;
  private string TestFile => Path.Join(root, "suite", "sub", "a.dfy");
  private string RunArguments => Path.Join(root, "run-arguments");

  public RustTestsListTests(ITestOutputHelper output) {
    this.output = output;
    Skip.If(OperatingSystem.IsWindows(), "The stand-ins for dafny and cargo are POSIX shell scripts.");
    Directory.CreateDirectory(Path.Join(root, "suite", "sub", "Output"));
    Directory.CreateDirectory(Path.Join(root, "with-cargo"));
    Directory.CreateDirectory(Path.Join(root, "without-cargo"));
    File.WriteAllText(TestFile, "");
    File.WriteAllText(TestFile + ".expect", "right\n");
    Script(Path.Join("with-cargo", "cargo"), "exit 0");
    List("sub/a.dfy");
  }

  public void Dispose() {
    Directory.Delete(root, true);
  }

  private void List(params string[] names) {
    File.WriteAllLines(Path.Join(root, "suite", "rust-tests.txt"), names.Prepend("# Comment"));
  }

  private string Script(string name, string body) {
    var path = Path.Join(root, name);
    File.WriteAllText(path, $"#!/bin/sh\n{body}\n");
    if (!OperatingSystem.IsWindows()) {
      File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
    }
    return path;
  }

  private record Result(int ExitCode, string Output, string Error);

  /// <summary>
  /// Runs TestDafny with a dafny whose `run` prints a line and ends with an exit code.
  /// </summary>
  private Result Run(string printed, int exitCode = 0, string compilers = "rs", bool cargo = true,
    string[] harnessArguments = null, string[] dafnyArguments = null) {
    File.Delete(RunArguments);
    var dafny = Script("dafny",
      $"[ \"$1\" = run ] || exit 0\necho \"$@\" >> '{RunArguments}'\necho '{printed}'\nexit {exitCode}");
    var start = new ProcessStartInfo("dotnet") { RedirectStandardOutput = true, RedirectStandardError = true };
    foreach (var argument in new[] { typeof(MultiBackendTest).Assembly.Location, "for-each-compiler", "--dafny", dafny }
               .Concat(harnessArguments ?? []).Append(TestFile).Append("--").Concat(dafnyArguments ?? [])) {
      start.ArgumentList.Add(argument);
    }
    start.Environment["PATH"] = Path.Join(root, cargo ? "with-cargo" : "without-cargo");
    start.Environment.Remove("DAFNY_INTEGRATION_TESTS_UPDATE_EXPECT_FILE");
    start.Environment.Remove("DAFNY_INTEGRATION_TESTS_ONLY_COMPILERS");
    if (compilers != null) {
      start.Environment["DAFNY_INTEGRATION_TESTS_ONLY_COMPILERS"] = compilers;
    }
    using var process = Process.Start(start)!;
    var error = process.StandardError.ReadToEndAsync();
    var standardOutput = process.StandardOutput.ReadToEnd();
    process.WaitForExit();
    var result = new Result(process.ExitCode, standardOutput, error.Result);
    output.WriteLine(result.ToString());
    return result;
  }

  private string[] RustRuns() {
    return File.Exists(RunArguments)
      ? File.ReadAllLines(RunArguments).Where(line => line.Contains("--target:rs")).ToArray()
      : [];
  }

  [SkippableFact]
  public void ListedTestThatMatchesPasses() {
    var result = Run("right");
    Assert.Equal(0, result.ExitCode);
    Assert.Equal("", result.Error);
    Assert.Contains(RequiredOption, Assert.Single(RustRuns()));
  }

  [SkippableTheory]
  [InlineData("wrong", 0)]
  [InlineData("right", 3)]
  [InlineData("known problem", 3)] // The .rs.check file does not excuse a listed test
  [InlineData("a.dfy(1,1): Error: Feature not supported for this compilation target: Iterators", 3)]
  [InlineData("x Microsoft.Dafny.UnsupportedInvalidOperationException", 3)]
  public void ListedTestThatDoesNotMatchFails(string printed, int exitCode) {
    File.WriteAllText(TestFile + ".rs.check", "// CHECK: known problem\n");
    var result = Run(printed, exitCode);
    Assert.NotEqual(0, result.ExitCode);
    Assert.Contains("listed in rust-tests.txt", result.Output);
    Assert.Contains(printed, result.Output);
  }

  [SkippableFact]
  public void ListedTestThatShouldFailButSucceedsFails() {
    Assert.NotEqual(0, Run("right", harnessArguments: ["--run-fails"]).ExitCode);
    Assert.Equal(0, Run("right", 1, harnessArguments: ["--run-fails"]).ExitCode);
  }

  [SkippableFact]
  public void RustExpectFileComesFirst() {
    File.WriteAllText(TestFile + ".rs.expect", "different\n");
    Assert.Equal(0, Run("different").ExitCode);
    Assert.NotEqual(0, Run("right").ExitCode);
  }

  [SkippableFact]
  public void UnlistedTestIsReportedOnlyIfItMatches() {
    List("a.dfy", "sub/a.dfy.expect", "# sub/a.dfy");
    var result = Run("right");
    Assert.Equal(0, result.ExitCode);
    Assert.Contains(AddNote, result.Error);
    Assert.DoesNotContain(AddNote, result.Output);
    Assert.Contains(RequiredOption, Assert.Single(RustRuns()));

    foreach (var (printed, exitCode) in new[] { ("wrong", 0), ("right", 3) }) {
      result = Run(printed, exitCode);
      Assert.Equal(0, result.ExitCode);
      Assert.Contains("(non-blocking)", result.Output);
      Assert.DoesNotContain(AddNote, result.Output + result.Error);
    }
  }

  [SkippableFact]
  public void DefaultRunBuildsOnlyListedTests() {
    Run("right", compilers: null);
    Assert.Contains(RequiredOption, Assert.Single(RustRuns()));

    List();
    var result = Run("right", compilers: null);
    Assert.DoesNotContain(RequiredOption, Assert.Single(RustRuns()));
    Assert.DoesNotContain(AddNote, result.Output + result.Error);

    // An option of the test itself is not a request to look for new matches.
    Run("right", compilers: null, harnessArguments: ["--compilers", "rs"]);
    Assert.DoesNotContain(RequiredOption, Assert.Single(RustRuns()));
  }

  [SkippableFact]
  public void OtherBackendsOnlyDoNotRunRust() {
    Assert.Equal(0, Run("right", compilers: "cs").ExitCode);
    Assert.Empty(RustRuns());
    Assert.NotEmpty(File.ReadAllLines(RunArguments));
    Assert.DoesNotContain(RequiredOption, File.ReadAllText(RunArguments));
  }

  [SkippableFact]
  public void OptionOfTheTestIsNotRepeated() {
    Run("right", dafnyArguments: [RequiredOption]);
    Assert.Equal(2, Assert.Single(RustRuns()).Split(RequiredOption).Length);
  }

  [SkippableFact]
  public void RelaxedDefiniteAssignmentCannotRunOnRust() {
    var result = Run("right", dafnyArguments: ["--relax-definite-assignment"]);
    Assert.NotEqual(0, result.ExitCode);
    Assert.Contains("cannot run on Rust", result.Output);

    List();
    result = Run("right", dafnyArguments: ["--relax-definite-assignment"]);
    Assert.Equal(0, result.ExitCode);
    Assert.Contains("Rust was not tested: --relax-definite-assignment", result.Error);
    Assert.Empty(RustRuns());
  }

  [SkippableFact]
  public void MissingCargoIsReportedAndDoesNotFail() {
    var result = Run("wrong", cargo: false);
    Assert.Equal(0, result.ExitCode);
    Assert.Contains("cargo was not found. This test is listed", result.Error);
    Assert.Empty(RustRuns());

    // A cargo that does not work is not a missing one.
    Script(Path.Join("with-cargo", "cargo"), "exit 1");
    Assert.NotEqual(0, Run("wrong").ExitCode);
  }

  private class Log : ITestOutputHelper {
    public readonly List<string> Lines = [];
    public void WriteLine(string message) => Lines.Add(message);
    public void WriteLine(string format, params object[] args) => Lines.Add(string.Format(format, args));
  }

  [SkippableFact]
  public void LogOfAPassingLitTestShowsItsErrorOutput() {
    var script = Script("note", "echo the note >&2");
    File.WriteAllText(TestFile, "// RUN: %note\n");
    var config = new LitTestConfiguration(new Dictionary<string, object>(),
      new Dictionary<string, Func<IEnumerable<string>, LitTestConfiguration, ILitCommand>> {
        ["%note"] = (arguments, _) => new ShellLitCommand(script, arguments, ["PATH"])
      }, [], []);
    var log = new Log();
    LitTestCase.Run(TestFile, config, log);
    Assert.Contains(log.Lines, line => line.Contains("the note"));
  }
}
