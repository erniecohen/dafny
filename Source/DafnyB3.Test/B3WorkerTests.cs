using System.Diagnostics;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;
using DafnyB3;
using DafnyB3.Solver;
using Xunit;

/// <summary>The rules that turn B3's report and the session's record into one unit outcome.</summary>
public class UnitVerdictTests {
  private static GoalResult Goal(int i, Outcome outcome) => new($"goal-{i}", outcome, "(assert (not g))", null);
  private static B3Report Report(params (bool Refute, bool Proved)[] goals) =>
    new(goals.Select(g => new B3Goal(g.Refute, g.Proved)).ToList(), 0);

  [Fact]
  public void EveryCheckProvedProvesTheUnit() {
    var result = UnitVerdict.Decide(Report((false, true), (false, true)), [Goal(0, Outcome.Proved), Goal(1, Outcome.Proved)], null);
    Assert.Equal(Outcome.Proved, result.Outcome);
  }

  [Fact]
  public void OneProvedCheckDoesNotProveTheOthers() {
    var result = UnitVerdict.Decide(Report((false, true), (false, false)), [Goal(0, Outcome.Proved), Goal(1, Outcome.Failed)], null);
    Assert.Equal(Outcome.Failed, result.Outcome);
  }

  // A reach goal is the negation of the reached condition: an exact sat means reachable, which is success.
  [Fact]
  public void AReachGoalSucceedsOnlyOnAnExactSat() {
    Assert.Equal(Outcome.Proved, UnitVerdict.Decide(Report((true, false)), [Goal(0, Outcome.Failed)], null).Outcome);
    Assert.Equal(Outcome.Failed, UnitVerdict.Decide(Report((true, true)), [Goal(0, Outcome.Proved)], null).Outcome);
  }

  [Theory]
  [InlineData(Outcome.Unknown)]
  [InlineData(Outcome.Timeout)]
  [InlineData(Outcome.ResourceLimit)]
  public void AnUndecidedGoalIsNeverSuccessWhateverItsPolarity(Outcome undecided) {
    Assert.Equal(undecided, UnitVerdict.Decide(Report((false, false)), [Goal(0, undecided)], null).Outcome);
    Assert.Equal(undecided, UnitVerdict.Decide(Report((true, false)), [Goal(0, undecided)], null).Outcome);
  }

  [Fact]
  public void ADefiniteFailureOutranksAnUndecidedGoal() {
    var result = UnitVerdict.Decide(Report((false, false), (false, false)), [Goal(0, Outcome.Unknown), Goal(1, Outcome.Failed)], null);
    Assert.Equal(Outcome.Failed, result.Outcome);
  }

  [Fact]
  public void AnUnreachedReachStatementFailsTheUnit() {
    var proved = new B3Report([new B3Goal(false, true)], 1);
    Assert.Equal(Outcome.Failed, UnitVerdict.Decide(proved, [Goal(0, Outcome.Proved)], null).Outcome);
    Assert.Equal(Outcome.Failed, UnitVerdict.Decide(new B3Report([], 1), [], null).Outcome);
  }

  [Fact]
  public void NoGoalsIsNotAProof() {
    Assert.Equal(Outcome.Unsupported, UnitVerdict.Decide(Report(), [], null).Outcome);
  }

  [Fact]
  public void AccountsThatDisagreeAreAToolError() {
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, true)), [], null).Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report(), [Goal(0, Outcome.Proved)], null).Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, true)), [Goal(0, Outcome.Failed)], null).Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Proved)], null).Outcome);
  }

  [Fact]
  public void ABrokenSessionIsNeverAProof() {
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, true)), [Goal(0, Outcome.Proved)], "poisoned").Outcome);
    Assert.Equal(Outcome.Timeout, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Timeout)], "poisoned").Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Timeout), Goal(1, Outcome.Proved)], "poisoned").Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.ToolError)], null).Outcome);
    Assert.Equal(Outcome.Cancelled, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Cancelled)], null).Outcome);
  }
}

/// <summary>The broker between B3's command stream and the hardened session, against the pinned Z3.</summary>
public class SolverBrokerTests {
  private static async Task<SolverBroker> Open() => new(await SolverSession.StartAsync(
    new SolverCommand(B3Fixtures.Z3, ["-in"]), new SolverOptions(TimeSpan.FromSeconds(60))), CancellationToken.None);

  // B3's start-up and goal shape (ExternalSolvers.StartSmtSolverProcess, REngine.Prove, SolverState.Prove).
  private static void Startup(SolverBroker broker) {
    broker.Send("(set-logic ALL)");
    broker.Send("(set-option :produce-models true)");
    broker.Send("(set-option :auto_config false)");
    broker.Send("(set-option :smt.mbqi false)");
  }

  private static string Prove(SolverBroker broker, string goal) {
    broker.Send("(push)");
    broker.Send("(push)");
    broker.Send($"(assert (not {goal}))");
    broker.Send("(check-sat)");
    var answer = broker.ReadLine();
    if (answer != "unsat") {
      broker.Send("(get-model)");
      Assert.Equal("()", broker.ReadLine());
    }
    broker.Send("(pop)");
    broker.Send("(pop)");
    return answer;
  }

  [Fact]
  public async Task GoalsAreDecidedByTheSessionInTheirOwnScope() {
    var broker = await Open();
    await using var _ = broker.Session;
    Startup(broker);
    broker.Send("(declare-fun x () Int)");
    broker.Send("(push)");
    broker.Send("(assert (> x 0))");
    Assert.Equal("unsat", Prove(broker, "(> x (- 1))"));
    Assert.Equal("sat", Prove(broker, "(> x 1)"));
    broker.Send("(pop)");
    // The context assumption was popped: it must not prove this goal.
    Assert.Equal("sat", Prove(broker, "(> x 0)"));
    Assert.Equal([Outcome.Proved, Outcome.Failed, Outcome.Failed], broker.Goals.Select(g => g.Outcome));
    Assert.Null(broker.Failure);
    Assert.Equal(0, broker.Session.Depth);
    await broker.Session.CloseAsync();
  }

  [Theory]
  [InlineData("(check-sat)")]                 // a check outside a goal scope
  [InlineData("(push)", "(check-sat)")]       // a scope without a goal
  [InlineData("(push)", "(assert (> 1 0))", "(check-sat)")] // an assertion that is not a negated goal
  [InlineData("(get-model)")]
  [InlineData("(exit)")]
  [InlineData("(echo \"x\")")]
  [InlineData("(set-option :print-success false)")]
  [InlineData("(set-option :rlimit 1)")]
  [InlineData("(pop)")]                       // no open scope
  [InlineData("(assert (> 1 0)) (assert true)")] // not one command
  public async Task AnyOtherShapePoisonsTheBroker(params string[] commands) {
    var broker = await Open();
    await using var _ = broker.Session;
    Assert.ThrowsAny<Exception>(() => { foreach (var command in commands) { broker.Send(command); } });
    Assert.NotNull(broker.Failure);
    Assert.Throws<BrokerException>(() => broker.Send("(push)"));
    Assert.Throws<BrokerException>(() => broker.ReadLine());
    Assert.Empty(broker.Goals);
  }

  [Fact]
  public async Task AReplyMustBeReadBeforeTheNextCommandAndOnlyOnce() {
    var broker = await Open();
    await using var _ = broker.Session;
    Assert.Throws<BrokerException>(() => broker.ReadLine());
    broker = await Open();
    await using var __ = broker.Session;
    broker.Send("(push)");
    broker.Send("(assert (not true))");
    broker.Send("(check-sat)");
    Assert.Throws<BrokerException>(() => broker.Send("(pop)"));
  }

  [Fact]
  public async Task AfterAnAnswerOnlyTheGoalsPopMayFollow() {
    var broker = await Open();
    await using var _ = broker.Session;
    broker.Send("(push)");
    broker.Send("(assert (not true))");
    broker.Send("(check-sat)");
    Assert.Equal("unsat", broker.ReadLine());
    Assert.Throws<BrokerException>(() => broker.Send("(declare-fun y () Int)"));
  }
}

/// <summary>
/// The worker end to end: request, the checked B3 snapshot, the broker, the pinned Z3 5.1.0, and the
/// client's correlated account. Positive, negative and vacuity controls.
/// </summary>
public class B3WorkerTests {
  private static Request Request(string unit, string source) =>
    new(Protocol.SourceVersion, Guid.NewGuid().ToString("N"), unit, [unit], source);

  private static WorkerCommand Worker(params string[] solver) => Worker([], solver);

  private static WorkerCommand Worker(string[] options, params string[] solver) {
    var arguments = new List<string> { B3Fixtures.WorkerDll, "--protocol-v2" };
    arguments.AddRange(options);
    if (solver.Length == 0) {
      arguments.AddRange(["--solver", B3Fixtures.Z3]);
    } else {
      arguments.AddRange(["--solver", solver[0]]);
      foreach (var argument in solver[1..]) { arguments.AddRange(["--solver-arg", argument]); }
    }
    return new WorkerCommand(B3Fixtures.Dotnet, arguments);
  }

  private static async Task<Outcome> Verify(string unit, string source, WorkerCommand? command = null) {
    var report = await WorkerClient.VerifyAsync(command ?? Worker(), Request(unit, source), TimeSpan.FromMinutes(5));
    return Assert.Single(report.Outcomes, o => o.Key == unit).Value;
  }

  [Fact]
  public async Task AProvableUnitIsProvedThroughTheClient() {
    var receipt = await WorkerClient.CheckAsync(Worker(), Request("P", """
      procedure P(x: int)
        requires 0 <= x
      {
        check 0 <= x + 1
        assert x + 1 > x
        check x >= 0
      }
      """), TimeSpan.FromMinutes(5));
    Assert.Contains("B3 unit P: Proved: 3 goals proved", receipt.StandardError);
  }

  [Theory]
  [InlineData("procedure P() { check false }", Outcome.Failed)]
  [InlineData("procedure P(x: int) requires x > 0 { check x > 0 check x > 1 check x >= 0 }", Outcome.Failed)]
  [InlineData("procedure P(x: int, out y: int) ensures y > 0 { y := x }", Outcome.Failed)]
  [InlineData("procedure P(x: int, out y: int) requires x > 0 ensures y > 0 { y := x }", Outcome.Proved)]
  [InlineData("procedure P() { }", Outcome.Unsupported)]
  public async Task ChecksAreDecidedByTheirExactAnswers(string source, Outcome expected) {
    Assert.Equal(expected, await Verify("P", source));
  }

  // Vacuity: false is not provable in an empty context, but an assumed false context proves it, so the
  // positive control above does not pass merely because everything passes.
  [Fact]
  public async Task FalseIsProvedOnlyUnderAFalseAssumption() {
    Assert.Equal(Outcome.Failed, await Verify("P", "procedure P() { check false }"));
    Assert.Equal(Outcome.Proved, await Verify("P", "procedure P() { assume false check false }"));
    Assert.Equal(Outcome.Failed, await Verify("P", "procedure P(x: int) requires x > 0 { assume x > 1 check false }"));
  }

  [Theory]
  [InlineData("procedure P(x: int) requires x < 100 { reach x < 100 }", Outcome.Proved)]
  [InlineData("procedure P() { reach false }", Outcome.Failed)]
  [InlineData("procedure P(x: int) requires x < 100 { reach x == 120 }", Outcome.Failed)]
  [InlineData("procedure P() { return reach true }", Outcome.Failed)]
  [InlineData("procedure P() { assume false reach true }", Outcome.Failed)]
  public async Task ReachStatementsAreDecidedWithTheirOwnPolarity(string source, Outcome expected) {
    Assert.Equal(expected, await Verify("P", source));
  }

  [Fact]
  public async Task OnlyTheSelectedUnitIsVerified() {
    const string source = "procedure P() { check true } procedure Q() { check false }";
    Assert.Equal(Outcome.Proved, await Verify("P", source));
    Assert.Equal(Outcome.Failed, await Verify("Q", source));
  }

  [Theory]
  [InlineData("Q", "procedure P() { check true }")]   // no such unit
  [InlineData("P", "procedure P( { check true }")]    // parse error
  [InlineData("P", "procedure P() { check 1 }")]      // type error
  [InlineData("P", "procedure P() { check x }")]      // resolution error
  public async Task InputThatDoesNotSelectAWellFormedUnitIsAToolError(string unit, string source) {
    Assert.Equal(Outcome.ToolError, await Verify(unit, source));
  }

  // The solver is trusted for its answers, but nothing else about it is: through the worker, a solver that
  // proves everything cannot pass a reach check, and every transcript fault is a tool error.
  [Theory]
  [InlineData("unsat", "procedure P() { check false }", Outcome.Proved)]
  [InlineData("unsat", "procedure P() { reach true }", Outcome.Failed)]
  [InlineData("sat", "procedure P() { check true }", Outcome.Failed)]
  [InlineData("unknown-incomplete", "procedure P() { check true }", Outcome.Unknown)]
  [InlineData("unknown-memout", "procedure P() { reach true }", Outcome.ResourceLimit)]
  [InlineData("eof-check", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("error-check", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("duplicate-unsat", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("omit-goal-ack", "procedure P() { check true }", Outcome.Timeout)] // waits for the acknowledgement
  [InlineData("error-push", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("error-decl", "procedure P(x: int) { check x == x }", Outcome.ToolError)]
  [InlineData("exit-nonzero", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("trailing-exit", "procedure P() { check true }", Outcome.ToolError)]
  [InlineData("stale-startup", "procedure P() { check true }", Outcome.ToolError)]
  public async Task AFaultySolverCannotProveAUnitItDidNotProve(string mode, string source, Outcome expected) {
    var command = Worker(["--goal-deadline-seconds", "5"], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-" + mode);
    var outcome = await Verify("P", source, command);
    Assert.Equal(expected, outcome);
  }

  [Theory]
  [InlineData("--protocol-v2")]
  [InlineData("--protocol-v2", "--solver", "z3")]                 // no PATH lookup
  [InlineData("--protocol-v2", "--solver", "/a", "--rlimit", "0")]
  [InlineData("--protocol-v2", "--solver", "/a", "--unknown", "1")]
  public async Task TheWorkerRequiresAnExplicitSolver(params string[] arguments) {
    var (code, output) = await RunWorker(arguments, JsonSerializer.Serialize(Request("P", "procedure P() { check true }")) + "\n");
    Assert.Equal(2, code);
    Assert.Equal("", output);
  }

  [Fact]
  public async Task TheWorkersModeAndTheRequestVersionMustAgree() {
    var v1 = new Request(Protocol.Version, "r", "P", ["P"]);
    var (code, output) = await RunWorker(["--protocol-v2", "--solver", B3Fixtures.Z3], JsonSerializer.Serialize(v1) + "\n");
    Assert.Equal(2, code);
    Assert.Equal("", output);
    (code, output) = await RunWorker(["--protocol-v1"], JsonSerializer.Serialize(Request("P", "procedure P() { check true }")) + "\n");
    Assert.Equal(2, code);
    Assert.Equal("", output);
  }

  [Fact]
  public void AVersionTwoManifestIsExactlyItsUnit() {
    Protocol.Validate(Request("P", "procedure P() { }"));
    Assert.Throws<ProtocolException>(() => Protocol.Validate(new Request(Protocol.SourceVersion, "r", "P", ["P", "Q"], "x")));
    Assert.Throws<ProtocolException>(() => Protocol.Validate(new Request(Protocol.SourceVersion, "r", "P", ["Q"], "x")));
    Assert.Throws<ProtocolException>(() => Protocol.Validate(new Request(Protocol.SourceVersion, "r", "P", ["P"])));
    Assert.Throws<ProtocolException>(() => Protocol.Validate(new Request(Protocol.SourceVersion, "r", "P", ["P"], "")));
    Assert.Throws<ProtocolException>(() => Protocol.Validate(new Request(Protocol.Version, "r", "P", ["P"], "x")));
  }

  // A solver that hangs at its first check, with a child process: the goal's deadline ends the check,
  // and the worker kills and reaps the solver's whole process tree before it answers. Repeatedly.
  [Fact]
  public async Task RepeatedFailuresLeaveNoSolverRunning() {
    for (var i = 0; i < 3; i++) {
      var pids = Path.GetTempFileName();
      try {
        var command = Worker(["--goal-deadline-seconds", "2"], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-tree", pids);
        Assert.Equal(Outcome.Timeout, await Verify("P", "procedure P() { check true }", command));
        foreach (var pid in File.ReadAllText(pids).Split(',').Select(int.Parse)) {
          Assert.True(Exited(pid), $"solver process {pid} is still running");
        }
      } finally {
        File.Delete(pids);
      }
    }
  }

  private static bool Exited(int pid) {
    try {
      using var process = Process.GetProcessById(pid);
      return process.WaitForExit(5000);
    } catch (ArgumentException) {
      return true;
    }
  }

  private static async Task<(int Code, string Output)> RunWorker(string[] arguments, string input) {
    using var worker = Process.Start(new ProcessStartInfo(B3Fixtures.Dotnet) {
      UseShellExecute = false, RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true,
      ArgumentList = { B3Fixtures.WorkerDll }
    }.WithArguments(arguments))!;
    await worker.StandardInput.WriteAsync(input);
    worker.StandardInput.Close();
    var output = await worker.StandardOutput.ReadToEndAsync();
    await worker.WaitForExitAsync().WaitAsync(TimeSpan.FromMinutes(2));
    return (worker.ExitCode, output);
  }
}

/// <summary>
/// What the worker consumes is the checked snapshot and nothing else: every vendored file matches the
/// provenance manifest, the worker's Dafny project excludes only the three files it names, and no trusted
/// premise (assumption, axiom, unchecked termination, or the pinned Expect helper) is in consumed source.
/// </summary>
public class B3SourcePolicyTests {
  private static string Root => B3Fixtures.RepositoryRoot;

  [Fact]
  public void EveryVendoredFileMatchesTheProvenanceManifest() {
    using var manifest = JsonDocument.Parse(File.ReadAllText(Path.Combine(Root, "ThirdParty/B3/UPSTREAM.json")));
    var files = manifest.RootElement.GetProperty("files").EnumerateArray().ToList();
    Assert.NotEmpty(files);
    foreach (var file in files) {
      var path = Path.Combine(Root, "ThirdParty/B3", file.GetProperty("path").GetString()!);
      var hash = Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant();
      Assert.True(hash == file.GetProperty("sha256").GetString(), $"{path} does not match UPSTREAM.json");
    }
  }

  [Fact]
  public void ConsumedSourceHasNoTrustedPremise() {
    var consumed = ConsumedSource().ToList();
    Assert.True(consumed.Count > 30, "the worker consumes the snapshot's source");
    var premise = new Regex(@"\bassume\s|\{:axiom\}|@Axiom|\{:termination\s+false\}|@AssumeCrossModuleTermination|decreases\s+\*|\bExpect\s*\(");
    foreach (var file in consumed) {
      var lines = File.ReadAllLines(file);
      for (var i = 0; i < lines.Length; i++) {
        var code = lines[i].Split("//")[0];
        Assert.False(premise.IsMatch(code), $"{file}:{i + 1}: {lines[i].Trim()}");
      }
    }
  }

  [Fact]
  public void OnlyTheProcessHandleIsNative() {
    var externs = ConsumedSource().SelectMany(file => File.ReadAllLines(file)
      .Where(line => line.Contains("{:extern}")).Select(line => (file, line.Trim()))).ToList();
    Assert.All(externs, e => Assert.EndsWith(Path.Combine("Util", "OSProcesses.dfy"), e.file));
    Assert.Equal(5, externs.Count); // the class and its four contract-free methods
  }

  private static IEnumerable<string> ConsumedSource() {
    var config = File.ReadAllText(Path.Combine(Root, "Source/DafnyB3.Worker/B3/dfyconfig.toml"));
    var excluded = new[] { "Driver/Main.dfy", "Util/StdinReader.dfy", "Solver/TestExternalSolvers.dfy" };
    Assert.Contains("includes = [\"../../../ThirdParty/B3/src/**/*.dfy\", \"B3Unit.dfy\"]", config);
    foreach (var name in excluded) { Assert.Contains($"\"../../../ThirdParty/B3/src/{name}\"", config); }
    // The three named files and editor backups; nothing else is excluded.
    Assert.Equal(excluded.Length + 1, Regex.Matches(config, @"^\s*""\.\./\.\./\.\./ThirdParty/B3/", RegexOptions.Multiline).Count);
    return Directory.EnumerateFiles(Path.Combine(Root, "ThirdParty/B3/src"), "*.dfy", SearchOption.AllDirectories)
      .Where(file => !excluded.Any(name => file.Replace('\\', '/').EndsWith("src/" + name)))
      .Append(Path.Combine(Root, "Source/DafnyB3.Worker/B3/B3Unit.dfy"));
  }
}

internal static class B3Fixtures {
  public static string Dotnet => Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host
    ? host : Process.GetCurrentProcess().MainModule!.FileName;
  public static string TestDll => typeof(B3Fixtures).Assembly.Location;
  public static string WorkerDll => Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll");
  public static string RepositoryRoot {
    get {
      for (var dir = new DirectoryInfo(AppContext.BaseDirectory); dir != null; dir = dir.Parent) {
        if (Directory.Exists(Path.Combine(dir.FullName, "ThirdParty", "B3"))) { return dir.FullName; }
      }
      throw new InvalidOperationException("Repository root not found");
    }
  }

  private static readonly Lazy<string> PinnedZ3 = new(() => {
    var candidates = new List<string>();
    if (Environment.GetEnvironmentVariable("Z3") is { Length: > 0 } fromEnvironment) { candidates.Add(fromEnvironment); }
    candidates.Add(Path.Combine(RepositoryRoot, "Binaries", "z3", "bin", "z3-5.1.0"));
    foreach (var candidate in candidates.Where(File.Exists)) {
      using var probe = Process.Start(new ProcessStartInfo(candidate, "--version") { RedirectStandardOutput = true })!;
      var version = probe.StandardOutput.ReadToEnd();
      probe.WaitForExit();
      Assert.StartsWith("Z3 version 5.1.0 ", version);
      return Path.GetFullPath(candidate);
    }
    throw new InvalidOperationException("Set Z3 to a Z3 5.1.0 executable (or install Binaries/z3/bin/z3-5.1.0)");
  });
  public static string Z3 => PinnedZ3.Value;

  public static ProcessStartInfo WithArguments(this ProcessStartInfo info, IEnumerable<string> arguments) {
    foreach (var argument in arguments) { info.ArgumentList.Add(argument); }
    return info;
  }
}
