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

  // A reach goal is the negation of the reached condition: an exact sat means reachable. A reach
  // statement is decided per statement: it fails only if none of its goals was sat, which B3 counts.
  [Fact]
  public void AReachStatementIsDecidedPerStatement() {
    Assert.Equal(Outcome.Proved, UnitVerdict.Decide(Report((true, false)), [Goal(0, Outcome.Failed)], null).Outcome);
    // Unreachable on one path, reached on another: proved.
    Assert.Equal(Outcome.Proved, UnitVerdict.Decide(Report((true, true), (true, false)),
      [Goal(0, Outcome.Proved), Goal(1, Outcome.Failed)], null).Outcome);
    // Unreachable on every path: B3 counts the statement as unreached, and the unit fails.
    Assert.Equal(Outcome.Failed, UnitVerdict.Decide(new B3Report([new B3Goal(true, true)], 1),
      [Goal(0, Outcome.Proved)], null).Outcome);
    // An exact unsat to a reach goal with nothing counted unreached is not a failure; a check's is.
    Assert.Equal(Outcome.Failed, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Failed)], null).Outcome);
  }

  [Theory]
  [InlineData(Outcome.Unknown)]
  [InlineData(Outcome.Timeout)]
  [InlineData(Outcome.ResourceLimit)]
  public void AnUndecidedGoalIsNeverSuccessWhateverItsPolarity(Outcome undecided) {
    Assert.Equal(undecided, UnitVerdict.Decide(Report((false, false)), [Goal(0, undecided)], null).Outcome);
    Assert.Equal(undecided, UnitVerdict.Decide(Report((true, false)), [Goal(0, undecided)], null).Outcome);
    // B3 counts a reach statement reached on an unknown; it still must not prove the unit.
    Assert.Equal(undecided, UnitVerdict.Decide(Report((true, true), (true, false)),
      [Goal(0, Outcome.Proved), Goal(1, undecided)], null).Outcome);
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
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Timeout)], "poisoned").Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Timeout), Goal(1, Outcome.Proved)], "poisoned").Outcome);
    Assert.Equal(Outcome.ToolError, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.ToolError)], null).Outcome);
    Assert.Equal(Outcome.Cancelled, UnitVerdict.Decide(Report((false, false)), [Goal(0, Outcome.Cancelled)], null).Outcome);
    // A session the solver ended at its resource limit is out of resource, whatever B3 reported before it.
    Assert.Equal(Outcome.ResourceLimit, UnitVerdict.Decide(Report((false, true)), [Goal(0, Outcome.Proved)], "limit", true).Outcome);
    Assert.Equal(Outcome.ResourceLimit, UnitVerdict.Decide(Report(), [], "limit", true).Outcome);
  }

  [Fact]
  public void AnInterruptionAlsoBlocksProofWhenNoFurtherGoalsWereRequested() {
    Assert.Equal(Outcome.ResourceLimit, UnitVerdict.Decide(Report((false, true)),
      [Goal(0, Outcome.Proved)], null, interruption: Outcome.ResourceLimit).Outcome);
    Assert.Equal(Outcome.ResourceLimit, UnitVerdict.Decide(Report(), [], null, interruption: Outcome.ResourceLimit).Outcome);
  }
}

// The broker blocks on asynchronous solver exchanges. Isolate its test collection so other
// collections do not compete for xUnit's limited continuation threads.
[CollectionDefinition(nameof(SolverBrokerTests), DisableParallelization = true)]
public class SolverBrokerCollection { }

/// <summary>The broker between B3's command stream and the hardened session, against the pinned Z3.</summary>
[Collection(nameof(SolverBrokerTests))]
public class SolverBrokerTests {
  private static SolverBroker Open() => new(() => SolverSession.StartAsync(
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
    var broker = Open();
    await using var _ = broker;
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
  [InlineData("limit-then-canceled-push", 1000L, Outcome.ResourceLimit, Outcome.ResourceLimit)]
  [InlineData("limit-then-canceled-push", null, Outcome.Unknown, Outcome.Unknown)]
  [InlineData("limit-then-canceled-pop", 1000L, Outcome.Timeout, Outcome.Timeout)]
  public async Task AnInterruptionRestartsBeforeTheNextGoal(string mode, long? limit, Outcome first, Outcome interruption) {
    var log = Path.GetTempFileName();
    try {
      var starts = 0;
      var options = new SolverOptions(TimeSpan.FromSeconds(5), ResourceLimit: limit);
      await using var broker = new SolverBroker(() => SolverSession.StartAsync(
        starts++ == 0 ? Fake(mode) : Fake("record", log), options), CancellationToken.None);
      Startup(broker);
      broker.Send("(declare-fun  x () Int)");
      broker.Send("(push)");
      broker.Send("(assert (> x 0))");

      Assert.Equal("unknown", Prove(broker, "(> x 1)"));
      Assert.Equal(first, Assert.Single(broker.Goals).Outcome);
      Assert.Equal(interruption, broker.Interruption);
      Assert.Equal(1, starts);

      // Context commands after retirement must also be applied, in order, before the next check.
      broker.Send("(pop)");
      broker.Send("(assert (= x 0))");
      Assert.Equal("unsat", Prove(broker, "(= x 0)"));
      Assert.Equal([first, Outcome.Proved], broker.Goals.Select(g => g.Outcome));
      Assert.Equal("(assert (not (= x 0)))", broker.Goals[1].SubmittedAssertion);
      Assert.Equal(2, starts);
      Assert.Null(broker.Failure);
      await broker.Session.CloseAsync();

      var commands = File.ReadLines(log).Where(line => !line.StartsWith("(echo ")).ToArray();
      var expected = new List<string> { "(set-option :print-success true)" };
      if (limit != null) { expected.Add($"(set-option :rlimit {limit})"); }
      expected.AddRange([
        "(set-logic ALL)", "(set-option :produce-models true)", "(set-option :auto_config false)",
        "(set-option :smt.mbqi false)", "(declare-fun x () Int)", "(push 1)", "(assert (> x 0))",
        "(push 1)", "(pop 1)", // The first goal's outer client scope.
        "(pop 1)", "(assert (= x 0))", "(push 1)", "(push 1)", "(assert (not (= x 0)))", "(check-sat)",
        "(pop 1)", "(pop 1)", "(exit)"
      ]);
      Assert.Equal(expected, commands);
    } finally {
      File.Delete(log);
    }
  }

  [Fact]
  public async Task ACommandCanceledBeforeTheFirstGoalIsReplayed() {
    var starts = 0;
    await using var broker = new SolverBroker(() => SolverSession.StartAsync(
      Fake(starts++ == 0 ? "canceled-push" : "unsat"), new SolverOptions(TimeSpan.FromSeconds(5), ResourceLimit: 1000)),
      CancellationToken.None);
    Startup(broker);

    Assert.Equal("unsat", Prove(broker, "true"));
    Assert.Equal(2, starts);
    Assert.Equal(Outcome.ResourceLimit, broker.Interruption);
    Assert.Equal(Outcome.Proved, Assert.Single(broker.Goals).Outcome);
    await broker.Session.CloseAsync();
  }

  [Theory]
  [InlineData("cancel-every-check", Outcome.ResourceLimit)]
  [InlineData("canceled-push", Outcome.Unknown)]
  public async Task RepeatedCancellationExhaustsTheRestartBudget(string mode, Outcome attempted) {
    var starts = 0;
    await using var broker = new SolverBroker(() => {
      starts++;
      return SolverSession.StartAsync(Fake(mode),
        new SolverOptions(TimeSpan.FromSeconds(5), ResourceLimit: 1000));
    }, CancellationToken.None);
    Startup(broker);

    for (var i = 0; i < 5; i++) {
      Assert.Equal("unknown", Prove(broker, "true"));
    }
    Assert.Equal(3, starts);
    Assert.Equal([attempted, attempted, attempted, Outcome.Unknown, Outcome.Unknown], broker.Goals.Select(g => g.Outcome));
    Assert.All(broker.Goals.Take(3), goal => Assert.Equal(attempted == Outcome.ResourceLimit, goal.SubmittedAssertion != null));
    Assert.All(broker.Goals.Skip(3), goal => Assert.Null(goal.SubmittedAssertion));
    Assert.Null(broker.Failure);
  }

  [Fact]
  public async Task AChangedPreambleCannotProveAfterRestart() {
    var starts = 0;
    await using var broker = new SolverBroker(() => SolverSession.StartAsync(
      Fake(starts == 0 ? "limit-then-canceled-pop" : "unsat"),
      new SolverOptions(TimeSpan.FromSeconds(5), ResourceLimit: 1000 + starts++)), CancellationToken.None);
    Startup(broker);

    Assert.Equal("unknown", Prove(broker, "false"));
    var error = Assert.Throws<BrokerException>(() => Prove(broker, "true"));
    Assert.Contains("Replayed solver preamble differs", error.Message);
    Assert.Equal(Outcome.Timeout, Assert.Single(broker.Goals).Outcome);
  }

  [Fact]
  public async Task AnIncompleteCheckCanBeFollowedByAProof() {
    var starts = 0;
    await using var broker = new SolverBroker(() => {
      starts++;
      return SolverSession.StartAsync(Fake("incomplete-then-unsat"),
        new SolverOptions(TimeSpan.FromSeconds(5), ResourceLimit: 1000));
    }, CancellationToken.None);
    Startup(broker);

    Assert.Equal("unknown", Prove(broker, "false"));
    Assert.Equal("unsat", Prove(broker, "true"));
    Assert.Equal([Outcome.Unknown, Outcome.Proved], broker.Goals.Select(g => g.Outcome));
    Assert.Equal(1, starts);
    await broker.Session.CloseAsync();
  }

  private static SolverCommand Fake(string mode, params string[] arguments) =>
    new(B3Fixtures.Dotnet, [B3Fixtures.TestDll, "smt-" + mode, ..arguments]);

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
    var broker = Open();
    await using var _ = broker;
    Assert.ThrowsAny<Exception>(() => { foreach (var command in commands) { broker.Send(command); } });
    Assert.NotNull(broker.Failure);
    Assert.Throws<BrokerException>(() => broker.Send("(push)"));
    Assert.Throws<BrokerException>(() => broker.ReadLine());
    Assert.Empty(broker.Goals);
  }

  [Fact]
  public async Task AReplyMustBeReadBeforeTheNextCommandAndOnlyOnce() {
    var broker = Open();
    await using var _ = broker;
    Assert.Throws<BrokerException>(() => broker.ReadLine());
    broker = Open();
    await using var __ = broker;
    broker.Send("(push)");
    broker.Send("(assert (not true))");
    broker.Send("(check-sat)");
    Assert.Throws<BrokerException>(() => broker.Send("(pop)"));
  }

  // Issue 767: a long string literal is a chain of sequence constructions, one level per character. The
  // broker forwards such commands intact, and the goal is still decided by the session alone.
  [Fact]
  public async Task DeeplyNestedCommandsAreDecided() {
    const int depth = 10000;
    static string Chain(int n) => string.Concat(Enumerable.Repeat("(f ", n)) + "x" + new string(')', n);
    await using var broker = Open();
    Startup(broker);
    broker.Send("(declare-fun f (Int) Int)");
    broker.Send("(declare-fun x () Int)");
    broker.Send("(declare-fun y () Int)");
    broker.Send($"(assert (= y {Chain(depth)}))");
    Assert.Equal("unsat", Prove(broker, $"(= y {Chain(depth)})"));
    Assert.Equal("sat", Prove(broker, $"(= y {Chain(depth + 1)})"));
    Assert.Equal([Outcome.Proved, Outcome.Failed], broker.Goals.Select(g => g.Outcome));
    Assert.Null(broker.Failure);
    await broker.Session.CloseAsync();
  }

  /// <summary>
  /// With a small limit the pinned Z3 exhausts it at a push, before any check, as for B3's axioms: the broker fails
  /// at the limit, and the unit is out of resource, never proved.
  /// </summary>
  [Fact]
  public async Task AnExhaustedLimitAtAPushIsOutOfResource() {
    await using var broker = new SolverBroker(() => SolverSession.StartAsync(new SolverCommand(B3Fixtures.Z3, ["-in"]),
      new SolverOptions(TimeSpan.FromSeconds(60), ResourceLimit: 1000)), CancellationToken.None);
    Startup(broker);
    broker.Send("(declare-sort M 0)");
    broker.Send("(declare-fun s (M Int) Int)");
    broker.Send("(declare-fun u (M Int Int) M)");
    Assert.Throws<BrokerException>(() => {
      for (var i = 0; i < 1000; i++) {
        broker.Send("(push)");
        broker.Send($"(assert (forall ((m M) (j Int) (v Int)) (! (or (= j {i}) (= (s (u m j v) {i}) (s m {i}))) :pattern ((s (u m j v) {i})))))");
      }
    });
    Assert.True(broker.FailedAtResourceLimit);
    Assert.Empty(broker.Goals);
    var verdict = UnitVerdict.Decide(new B3Report([new B3Goal(false, true)], 0), broker.Goals, broker.Failure,
      broker.FailedAtResourceLimit);
    Assert.Equal(Outcome.ResourceLimit, verdict.Outcome);
  }

  [Fact]
  public async Task AfterAnAnswerOnlyTheGoalsPopMayFollow() {
    var broker = Open();
    await using var _ = broker;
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
  public async Task ReusePreservesVerdictsAndCountsInEveryOrder() {
    var sources = new[] {
      "function F(): int axiom F() == 1 procedure P() { check F() == 1 }",
      "function F(): int axiom F() == 2 procedure P() { check F() == 2 }",
      "function F(): int axiom F() == 1 procedure P() { check false }"
    };
    var deadline = TimeSpan.FromSeconds(30);
    var fresh = new (Outcome Outcome, long? ResourceCount)[sources.Length];
    async Task<(Outcome, long?)> Solve(WorkerClient client, int index) {
      var report = await client.VerifyAsync(Request("P", sources[index]), deadline);
      return (report.Outcomes["P"], report.ResourceCount);
    }

    await using (var client = new WorkerClient(Worker(), reuse: false)) {
      for (var i = 0; i < sources.Length; i++) {
        fresh[i] = await Solve(client, i);
        Assert.Null(client.WorkerProcessId);
      }
    }
    Assert.Equal([Outcome.Proved, Outcome.Proved, Outcome.Failed], fresh.Select(result => result.Outcome));
    Assert.All(fresh, result => Assert.True(result.ResourceCount is > 0));

    int[][] orders = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    foreach (var order in orders) {
      await using var client = new WorkerClient(Worker());
      Assert.Equal(fresh[order[0]], await Solve(client, order[0]));
      var pid = Assert.IsType<int>(client.WorkerProcessId);
      foreach (var index in order.Skip(1)) {
        Assert.Equal(fresh[index], await Solve(client, index));
        Assert.Equal(pid, client.WorkerProcessId);
      }
    }
  }

  [Fact]
  public async Task ReuseRetiresTheProcessAtTheRequestLimit() {
    await using var client = new WorkerClient(Worker());
    Task<WorkerReport> Solve() =>
      client.VerifyAsync(Request("P", "procedure P() { check true }"), TimeSpan.FromSeconds(30));

    Assert.True((await Solve()).AllProved);
    var pid = Assert.IsType<int>(client.WorkerProcessId);
    for (var request = 1; request < Protocol.MaxWorkerRequests - 1; request++) {
      Assert.True((await Solve()).AllProved);
      Assert.Equal(pid, client.WorkerProcessId);
    }
    Assert.True((await Solve()).AllProved);
    Assert.Null(client.WorkerProcessId);
    Assert.True(Exited(pid));
    Assert.True((await Solve()).AllProved);
    var replacement = Assert.IsType<int>(client.WorkerProcessId);
    Assert.NotEqual(pid, replacement);
    await client.DisposeAsync();
    Assert.True(Exited(replacement));
  }

  [Theory]
  [InlineData("unknown-timeout", Outcome.Timeout)]
  [InlineData("hang-check", Outcome.Timeout)]
  [InlineData("eof-check", Outcome.ToolError)]
  public async Task AFailedExchangeRetiresOnlyItsOwnWorker(string mode, Outcome outcome) {
    var starts = Path.GetTempFileName();
    try {
      var worker = Worker(["--goal-deadline-seconds", "1"], B3Fixtures.Dotnet, B3Fixtures.TestDll,
        "smt-second-start", starts, mode);
      await using var client = new WorkerClient(worker);
      Task<WorkerReport> Solve() =>
        client.VerifyAsync(Request("P", "procedure P() { check true }") with { ReportProgress = true },
          TimeSpan.FromSeconds(15));

      Assert.True((await Solve()).AllProved);
      var first = Assert.IsType<int>(client.WorkerProcessId);
      var failed = await Solve();
      Assert.Equal(outcome, failed.Outcomes["P"]);
      Assert.Null(client.WorkerProcessId);
      Assert.True(Exited(first));
      Assert.True((await Solve()).AllProved);
      Assert.NotEqual(first, Assert.IsType<int>(client.WorkerProcessId));
      Assert.Equal(3, File.ReadAllLines(starts).Length);
    } finally {
      File.Delete(starts);
    }
  }

  [Fact]
  public Task CancellingTheSecondRequestReapsItsProcessTree() => WithPids(async (pidsFile, pids) => {
    var starts = Path.GetTempFileName();
    try {
      var worker = Worker([], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-second-start", starts, "tree", pidsFile);
      await using var client = new WorkerClient(worker);
      var request = Request("P", "procedure P() { check true }");
      var deadline = TimeSpan.FromSeconds(30);
      Assert.True((await client.VerifyAsync(request, deadline)).AllProved);
      var first = Assert.IsType<int>(client.WorkerProcessId);
      using var cancel = new CancellationTokenSource();
      var run = client.VerifyAsync(request with { RequestId = "cancelled" }, deadline, cancel.Token);
      try {
        pids.AddRange(await SolverAndWorker(pidsFile));
        Assert.False(run.IsCompleted);
        Assert.Equal(first, client.WorkerProcessId);
      } finally {
        await cancel.CancelAsync();
        await Assert.ThrowsAnyAsync<OperationCanceledException>(() => run);
      }
      AssertAllExited(pids);
      Assert.True(Exited(first));
      Assert.True((await client.VerifyAsync(request with { RequestId = "after" }, deadline)).AllProved);
      Assert.NotEqual(first, Assert.IsType<int>(client.WorkerProcessId));
    } finally {
      File.Delete(starts);
    }
  });

  // Issue 767: B3 parses and checks a program by recursion over its nesting, and a string literal of n
  // characters is nested n levels deep. On a pool thread's stack B3 overflowed, and the worker died, at
  // fewer than 100 levels. The worker runs B3 on a stack of its own (B3Runner.StackBytes).
  [Fact]
  public async Task DeeplyNestedProgramsAreVerified() {
    const int depth = 500;
    static string Chain(int n) => string.Concat(Enumerable.Repeat("f(", n)) + "0" + new string(')', n);
    const string declaration = "function f(x: int): int ";
    Assert.Equal(Outcome.Proved,
      await Verify("P", $"{declaration}procedure P() {{ check {Chain(depth)} == {Chain(depth)} }}"));
    Assert.Equal(Outcome.Failed,
      await Verify("P", $"{declaration}procedure P() {{ check {Chain(depth)} == {Chain(depth + 1)} }}"));
  }

  [Theory]
  [InlineData("1 + 1.0 == 2.0", "operands of +")]
  [InlineData("1 < 2.0", "operands of <")]
  [InlineData("true + false == true", "operator +")]
  [InlineData("-true == true", "operator -")]
  [InlineData("1.0 div 2.0 == 0.0", "operands of div")]
  [InlineData("1.0 mod 2.0 == 1.0", "operands of mod")]
  [InlineData("1 / 2 == 0.5", "operands of /")]
  [InlineData("@to_real(1.0) == 1.0", "operands of @to_real")]
  [InlineData("@to_int(1) == 1", "operands of @to_int")]
  [InlineData("1.0 == 1", "operator ==")]
  public void NativeRealOperatorsRejectWrongTypesBeforeSmt(string condition, string reason) {
    var resolved = Resolver.__default.Resolve(ParseProgram($"procedure P() {{ check {condition} }}"));
    Assert.True(resolved.is_Success);
    var result = TypeChecker.__default.TypeCheck(resolved.dtor_value);
    Assert.True(result.is_Fail);
    Assert.Contains(reason, result.dtor_error.ToVerbatimString(false));
  }

  [Fact]
  public void NativeRealCustomLiteralsCannotNameSmtTerms() {
    var resolved = Resolver.__default.Resolve(ParseProgram("procedure P() { check |x: real| == 0.0 }"));
    Assert.True(resolved.is_Failure);
    Assert.Contains("custom literal is not allowed for a built-in type", resolved.dtor_error.ToVerbatimString(false));
  }

  [Fact]
  public async Task NativeRealResolvedExpressionPrintsAndParsesWithTheSameMeaning() {
    const string conditionText = "@to_int(-1.001 / (@to_real(2) + 3.0)) == -1";
    var source = $"procedure P(x: real) requires {conditionText} {{ check x == x }}";
    var resolved = Resolver.__default.Resolve(ParseProgram(source));
    Assert.True(resolved.is_Success);
    var condition = Assert.Single(Assert.Single(resolved.dtor_value.dtor_procedures.Elements).Pre.Elements).dtor_e;
    var printed = condition._ToString(PrintUtil.BindingPower.Init).ToVerbatimString(false);
    Assert.Equal(conditionText, printed);
    Assert.Equal(Outcome.Proved, await Verify("P", $"procedure P() {{ check {printed} }}"));
    Assert.Equal(Outcome.Failed, await Verify("P", $"procedure P() {{ assume {printed} check false }}"));
    Assert.Equal(Outcome.Proved, await Verify("P", "procedure P() { check @to_int(-1.001) == -2 && 0.001 > 0.0 }"));
    Assert.Equal(Outcome.Proved, await Verify("P", "procedure P() { check (val x := 1.0 + 2.0 x == 3.0) }"));
    Assert.Equal(Outcome.Failed, await Verify("P", "procedure P(x: real) requires x == 0.1 { check false }"));
  }

  [Fact]
  public void NativeRealPrintsInRawAndResolvedPrograms() {
    const string condition = "@to_int(-0.001 / (@to_real(2) + 3.0)) == -1";
    var raw = ParseProgram($"procedure P() requires {condition} {{ check true }}");
    var resolved = Resolver.__default.Resolve(raw);
    Assert.True(resolved.is_Success);
    using var output = new StringWriter();
    var previous = Console.Out;
    try {
      Console.SetOut(output);
      Printer.__default.Program(raw);
      ResolvedPrinter.__default.Program(resolved.dtor_value);
    } finally {
      Console.SetOut(previous);
    }
    var programs = output.ToString().Split("// Resolved B3 program", StringSplitOptions.None);
    Assert.Equal(2, programs.Length);
    Assert.All(programs, program => Assert.Contains(condition, program));
  }

  [Fact]
  public void NativeRealOperatorsKeepTheirSmtSignatures() {
    Assert.Equal("/", RSolvers.RExpr.OperatorToString(RawAst.Operator.create_RealDiv()).ToVerbatimString(false));
    Assert.Equal("to_real", RSolvers.RExpr.OperatorToString(RawAst.Operator.create_ToReal()).ToVerbatimString(false));
    Assert.Equal("to_int", RSolvers.RExpr.OperatorToString(RawAst.Operator.create_ToInt()).ToVerbatimString(false));
  }

  [Theory]
  [InlineData("001", true)]
  [InlineData("", false)]
  [InlineData("0e1", false)]
  public void NativeRealFractionUsesDecimalDigits(string fraction, bool expected) {
    Assert.Equal(expected, Types.__default.IsDecimalFraction(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(fraction)));
  }

  [Theory]
  [InlineData("@bvadd(@bv_literal[8, 1](), @bv_literal[7, 1]())")]
  [InlineData("@bvnot(1)")]
  [InlineData("@bv2int(true)")]
  [InlineData("@int2bv[8](0.0)")]
  [InlineData("@extract[8, 0](@bv_literal[8, 0]())")]
  [InlineData("@extract[1, 2](@bv_literal[8, 0]())")]
  [InlineData("@concat(@bv_literal[8, 0](), 1)")]
  [InlineData("@bv_literal[8, 256]()")]
  public void NativeBitVectorsRejectIllTypedExpressions(string expression) {
    var resolved = Resolver.__default.Resolve(ParseProgram($"procedure P() requires {expression} == {expression} {{ check true }}"));
    Assert.True(resolved.is_Success);
    var pre = Assert.Single(Assert.Single(resolved.dtor_value.dtor_procedures.Elements).Pre.Elements).dtor_e;
    Assert.False(TypeChecker.__default.TypeCorrectExpr(pre));
    var result = TypeChecker.__default.TypeCheck(resolved.dtor_value);
    Assert.True(result.is_Fail);
    Assert.Contains("invalid bitvector signature", result.dtor_error.ToVerbatimString(false));
  }

  [Theory]
  [InlineData("procedure P(x: @bv0) { check true }")]
  [InlineData("procedure P() { check @bv_literal[0, 0]() == @bv_literal[0, 0]() }")]
  [InlineData("procedure P() { check @int2bv[0](0) == @int2bv[0](0) }")]
  public void NativeBitVectorsRejectZeroWidth(string source) {
    var parsed = Std.Parsers.StringBuilders.__default.Apply(Parser.__default.TopLevel,
      Dafny.Sequence<Dafny.Rune>.UnicodeFromString(source));
    Assert.False(parsed.is_ParseSuccess);
  }

  [Fact]
  public void NativeBitVectorsRejectWrongArity() {
    var raw = ParseProgram("procedure P() { check @bv_literal[8, 0](1) == @bv_literal[8, 0]() }");
    var resolved = Resolver.__default.Resolve(raw);
    Assert.True(resolved.is_Failure);
    Assert.Contains("expects 0 arguments", resolved.dtor_error.ToVerbatimString(false));
  }

  [Fact]
  public void NativeBitVectorsRejectCustomLiterals() {
    var resolved = Resolver.__default.Resolve(ParseProgram("procedure P() { check |x: @bv8| == @bv_literal[8, 0]() }"));
    Assert.True(resolved.is_Failure);
    Assert.Contains("custom literal is not allowed for a built-in type", resolved.dtor_error.ToVerbatimString(false));
  }

  [Fact]
  public void NativeBitVectorsCheckWideMagnitudes() {
    const int width = 32_768;
    var top = System.Numerics.BigInteger.One << (width - 1);
    Assert.True(Types.__default.FitsInBits(top, width));
    Assert.False(Types.__default.FitsInBits(top, width - 1));
  }

  [Fact]
  public async Task NativeBitVectorsPrintAndParseWithTheSameMeaning() {
    const string condition = "@bv2int(@extract[5, 2](@concat(x, @int2bv[4](3)))) == 8";
    const string source = $"procedure P(x: @bv4) requires {condition} {{ check x == x }}";
    var raw = ParseProgram(source);
    var resolved = Resolver.__default.Resolve(raw);
    Assert.True(resolved.is_Success);
    var pre = Assert.Single(Assert.Single(resolved.dtor_value.dtor_procedures.Elements).Pre.Elements).dtor_e;
    Assert.Equal(condition, pre._ToString(PrintUtil.BindingPower.Init).ToVerbatimString(false));
    var extract = pre.dtor_args.Elements.First().dtor_args.Elements.Single();
    Assert.Equal(Ast.Type.create_BitVectorType(4), extract.ExprType());

    using var output = new StringWriter();
    var previous = Console.Out;
    try {
      Console.SetOut(output);
      Printer.__default.Program(raw);
      ResolvedPrinter.__default.Program(resolved.dtor_value);
    } finally {
      Console.SetOut(previous);
    }
    var programs = output.ToString().Split("// Resolved B3 program", StringSplitOptions.None);
    Assert.Equal(2, programs.Length);
    foreach (var program in programs) {
      Assert.Contains("x: @bv4", program);
      Assert.Contains(condition, program);
    }
    // Bit 6 of the concat is set, so including it would change the result from 8 to 24.
    var check = $"procedure P(x: @bv4) requires x == @bv_literal[4, 6]() {{ check {condition} }}";
    Assert.Equal(Outcome.Proved, await Verify("P", check));
    Assert.Equal(Outcome.Failed, await Verify("P", $"procedure P(x: @bv4) {{ assume {condition} check false }}"));
  }

  private static RawAst._IProgram ParseProgram(string source) {
    var parsed = Std.Parsers.StringBuilders.__default.Apply(Parser.__default.TopLevel,
      Dafny.Sequence<Dafny.Rune>.UnicodeFromString(source));
    Assert.True(parsed.is_ParseSuccess);
    return parsed.dtor_result;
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

  // A runtime guard of the snapshot halts on a variable bound inside a let's right-hand side. The lowering never
  // produces one, so this input exercises the guard directly: its diagnostic names what failed, without a path.
  [Fact]
  public async Task AHaltOfTheSnapshotNamesTheMethodThatFailed() {
    const string source = "procedure P() { check (val x: int := ((val y: int := (1) y)) x) == 1 }";
    var report = await WorkerClient.VerifyAsync(Worker(), Request("P", source), TimeSpan.FromMinutes(5));
    Assert.Equal(Outcome.ToolError, report.Outcomes["P"]);
    Assert.Equal("B3 unit P: ToolError: B3 runtime failed in Substitute (HaltException)",
      report.Receipt.StandardError.Split('\n')[0].TrimEnd());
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
  // Unreachable on one branch, reachable on the other: reached (upstream test/verifier/reach.b3).
  [InlineData("procedure P(x: int) { if x > 10 { } else { } reach x == 5 }", Outcome.Proved)]
  // Unreachable on both branches: not reached.
  [InlineData("procedure P(x: int) requires x > 10 { if x > 20 { } else { } reach x == 5 }", Outcome.Failed)]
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

  // A rejected program is a tool error whose first diagnostic line, the only one the client reports, says what B3
  // rejected and why (https://github.com/erniecohen/dafny/issues/771): never B3's bare parse header "Error:".
  [Theory]
  [InlineData("P", "procedure P( { check true }", "B3 unit P: ToolError: B3 could not parse the program at line 1, column ")]
  [InlineData("P", "procedure P(c: bool, x: int) { check (if c (x + 1) else x) >= x }",
    "B3 unit P: ToolError: B3 could not parse the program at line 1, column ", "expected 'else'")]
  [InlineData("P", "procedure P() { check 1 }", "B3 unit P: ToolError: B3 rejected the program: ")]
  [InlineData("P", "procedure P() { check x }", "B3 unit P: ToolError: B3 rejected the program: undeclared variable: x")]
  public async Task ARejectedProgramSaysWhyOnItsFirstDiagnosticLine(string unit, string source, string expected,
    string? message = null) {
    var report = await WorkerClient.VerifyAsync(Worker(), Request(unit, source), TimeSpan.FromMinutes(5));
    Assert.Equal(Outcome.ToolError, report.Outcomes[unit]);
    var first = report.Receipt.StandardError.Split('\n')[0].TrimEnd();
    Assert.StartsWith(expected, first);
    Assert.DoesNotMatch(@":$", first);
    if (message != null) { Assert.Contains(message, first); }
  }

  [Fact]
  public void AParseFailureIsOneLineWithItsPositionAndMessages() {
    var source = "  check ((if V.c (V.x + 1) else V.x) >= V.x)" + new string(' ', 600);
    var failure = "Error:\n63: " + source + "\n" + new string(' ', 4 + 26) + "^\nexpected 'else', or\nexpected ')'\n";
    Assert.Equal("B3 could not parse the program at line 63, column 27: expected 'else', or expected ')'",
      B3Runner.Rejection(failure));
    Assert.Equal("B3 rejected the program: undeclared function: F.f", B3Runner.Rejection("undeclared function: F.f"));
    Assert.Equal("B3 rejected the program: no reason given", B3Runner.Rejection(""));
    Assert.Equal("B3 could not parse the program: no reason given", B3Runner.Rejection("Error:\n"));
    Assert.True(B3Runner.Rejection(new string('a', 2000)).Length <= 512);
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

  [Fact]
  public async Task ASolverLimitDoesNotBecomeAWorkerError() {
    var command = Worker(["--rlimit", "1000"], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-limit-then-canceled-push");
    Assert.Equal(Outcome.ResourceLimit, await Verify("P", "procedure P() { check true check false }", command));
  }

  // Issue 792: a quantifier's weight, from the parser to the solver's command. The recording solver proves every goal.
  // Without its weight, each command is the unweighted program's, and the default weight 1 is not written.
  [Theory]
  [InlineData("axiom forall x: int{0} pattern f(x) f(x) == x", "3", "weight 3 pattern")]
  [InlineData("axiom forall x: int{0} pattern f(x) f(x) == x", "0", "weight 0 pattern")]
  [InlineData("axiom forall x: int, b: bool{0} pattern f(x), p(b) pattern g(x, b) f(x) == x", "4294967295", "weight 4294967295 pattern")]
  [InlineData("axiom forall x: int pattern f(x) f(x) == 0 ==> (forall y: int{0} pattern f(y) f(y) == x)", "7", "weight 7 pattern")]
  [InlineData("axiom forall x: int{0} pattern f(x) f(x) == 0 ==> (forall y: int pattern f(y) f(y) == x)", "7", "weight 7 pattern")]
  [InlineData("axiom forall x: int pattern f(x) (forall y: int{0} pattern g(y, x == 0) g(y, x == 0) == x)", "7", "weight 7 pattern")]
  [InlineData("axiom forall x: int{0} pattern f(x) (forall y: int pattern g(y, x == 0) g(y, x == 0) == x)", "7", "weight 7 pattern")]
  [InlineData("axiom !(exists x: int{0} pattern f(x) f(x) == 5)", "12", "weight 12 pattern")]
  public async Task AQuantifiersWeightReachesTheSolver(string axiom, string weight, string text) {
    Assert.Contains(text, axiom.Replace("{0}", " weight " + weight));
    var plain = await Commands(axiom.Replace("{0}", ""));
    Assert.DoesNotContain(plain, command => command.Contains(":weight"));
    Assert.Equal(plain, await Commands(axiom.Replace("{0}", " weight 1")));
    var weighted = await Commands(axiom.Replace("{0}", " weight " + weight));
    var command = Assert.Single(weighted, command => command.Contains(":weight"));
    Assert.Contains($" :weight {weight} :pattern (", command);
    Assert.Equal(plain, weighted.Select(c => c.Replace($" :weight {weight}", "")));
  }

  [Fact]
  public async Task NestedQuantifiersKeepTheirOwnWeights() {
    var commands = await Commands("axiom forall x: int weight 5 pattern f(x) f(x) == 0 ==> (exists y: int weight 7 pattern p(y == x) p(y == x))");
    var command = Assert.Single(commands, command => command.Contains(":weight"));
    Assert.Matches(@"\(exists \(\(\S+ Int\)\) \(! \(p\S* \(= \S+ \S+\)\) :weight 7 :pattern \(\(p\S* \(= \S+ \S+\)\)\)\)\)\) :weight 5 :pattern \(", command);
    // Without a trigger too.
    commands = await Commands("axiom forall x: int weight 5 f(x) == x");
    Assert.Matches(@"\(! \(= \(f\S* \S+\) \S+\) :weight 5\)\)\)$", Assert.Single(commands, command => command.Contains(":weight")));
  }

  // "weight" is no keyword elsewhere: without a number after it, it starts the quantifier's body.
  [Theory]
  [InlineData("check forall x: int weight || x == x", Outcome.Proved)]
  [InlineData("check forall x: int weight", Outcome.Failed)]
  [InlineData("check forall x: int weight 3 weight || x == x", Outcome.Proved)]
  public async Task WeightRemainsAnIdentifier(string check, Outcome expected) =>
    Assert.Equal(expected, await Verify("P", $"procedure P(weight: bool) {{ {check} }}"));

  // With the pinned Z3: at weight 100 an axiom is not instantiated, unless the instance alone contradicts the goal.
  [Theory]
  [InlineData("", "f(1) >= 1", Outcome.Proved)]
  [InlineData(" weight 0", "f(1) >= 1", Outcome.Proved)]
  [InlineData(" weight 3", "f(1) >= 1", Outcome.Proved)]
  [InlineData(" weight 3", "f(1) >= 3", Outcome.Failed)]
  [InlineData(" weight 3", "f(1) >= 1 && false", Outcome.Failed)]
  [InlineData(" weight 100", "f(1) >= 1", Outcome.Failed)]
  public async Task TheSolverActsOnTheWeight(string weight, string condition, Outcome expected) {
    var outcome = await Verify("P", $"function f(x: int): int axiom forall x: int{weight} pattern f(x) f(x) > x procedure P() {{ check {condition} }}");
    Assert.Equal(expected == Outcome.Proved, outcome == Outcome.Proved);
  }

  /// <summary>The commands that the solver gets for a program with this axiom, without the synchronization.</summary>
  private static async Task<List<string>> Commands(string axiom) {
    var log = Path.GetTempFileName();
    try {
      var command = Worker(["--goal-deadline-seconds", "30"], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-record", log);
      Assert.Equal(Outcome.Proved, await Verify("P", "function f(x: int): int function p(b: bool): bool function g(x: int, b: bool): int " +
                                                     axiom + " procedure P() { check f(1) == 1 && p(true) && g(1, true) == 1 }", command));
      return File.ReadLines(log).Where(line => !line.StartsWith("(echo ")).ToList();
    } finally {
      File.Delete(log);
    }
  }

  // A limit exhausted at a push ends the session: before a check, at a push of the axioms, and at the goal's own
  // push. Through the worker that is out of resource, with the limit configured; without it, or with a truncated
  // reply, a tool error.
  [Theory]
  [InlineData("rlimit-push", "function F(): int axiom F() == 1 procedure P() { check F() == 1 }", true, Outcome.ResourceLimit)]
  [InlineData("rlimit-push", "procedure P() { check true }", true, Outcome.ResourceLimit)]
  [InlineData("rlimit-push", "function F(): int axiom F() == 1 procedure P() { check F() == 1 }", false, Outcome.ToolError)]
  [InlineData("rlimit-push-truncated", "function F(): int axiom F() == 1 procedure P() { check F() == 1 }", true, Outcome.ToolError)]
  public async Task AnExhaustedLimitIsOutOfResourceThroughTheWorker(string mode, string source, bool limited, Outcome expected) {
    string[] options = limited ? ["--goal-deadline-seconds", "5", "--rlimit", "1000"] : ["--goal-deadline-seconds", "5"];
    var command = Worker(options, B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-" + mode);
    Assert.Equal(expected, await Verify("P", source, command));
  }

  // Goals that each take most of the goal deadline, or a little more to return the answer and finish the exchange,
  // can together exceed the original request budget. A goal the solver reports as timed out retires the session
  // (issue 756). Later goals go to at most two replacement sessions (issue 759), each of which times out too, so
  // three goals are submitted, the rest are not, and the unit is a timeout.
  // The budget is just below the time the submitted goals take together, so that only renewing it lets the unit finish.
  // Within one budget a loaded machine must start the worker and a solver, or replace a solver, and finish a goal.
  [Theory]
  [InlineData("paced-incomplete", 1, 900, 4200, Outcome.Unknown, 5)]
  [InlineData("paced-incomplete", 1, 1250, 6000, Outcome.Unknown, 5)] // Includes time to return the answer and finish the exchange.
  [InlineData("paced-timeout", 3, 3000, 8700, Outcome.Timeout, 3)]
  public async Task SlowGoalsCanExceedTheOriginalRequestBudget(string mode, int goalSeconds, int delay, int budget,
    Outcome expected, int submitted) {
    Assert.True(budget < submitted * delay);
    var checks = Path.GetTempFileName();
    try {
      var command = Worker(["--goal-deadline-seconds", $"{goalSeconds}"], B3Fixtures.Dotnet, B3Fixtures.TestDll,
        "smt-" + mode, $"{delay}", checks, $"{goalSeconds * 1000}");
      var request = Request("P", "procedure P() { check true check true check true check true check true }")
        with { ReportProgress = true };
      var report = await WorkerClient.VerifyAsync(command, request, TimeSpan.FromMilliseconds(budget));
      Assert.Equal(expected, report.Outcomes["P"]);
      Assert.False(report.AllProved);
      Assert.Equal(submitted, File.ReadAllLines(checks).Length);
    } finally {
      File.Delete(checks);
    }
  }

  [Fact]
  public async Task UnresponsiveSolverIsACompletedGoalTimeout() {
    var command = Worker(["--goal-deadline-seconds", "1"], B3Fixtures.Dotnet, B3Fixtures.TestDll, "smt-hang-check");
    var request = Request("P", "procedure P() { check true }") with { ReportProgress = true };
    // The production limit. It includes a cold start of the worker and the solver on a loaded machine.
    var report = await WorkerClient.VerifyAsync(command, request, WorkerClient.GoalProgressDeadline(TimeSpan.FromSeconds(1)));
    Assert.Equal(Outcome.Timeout, report.Outcomes["P"]);
  }

  [Theory]
  [InlineData("--protocol-v2")]
  [InlineData("--protocol-v2", "--solver", "z3")]                 // no PATH lookup
  [InlineData("--protocol-v2", "--solver", "/a", "--rlimit", "0")]
  [InlineData("--protocol-v2", "--solver", "/a", "--unknown", "1")]
  [InlineData("--protocol-v2", "--solver", "/a", "--solver", "/b")]
  [InlineData("--protocol-v2", "--solver", "/a", "--rlimit", "5", "--rlimit", "6")]
  [InlineData("--protocol-v2", "--solver", "/a", "--goal-deadline-seconds", "5", "--goal-deadline-seconds", "6")]
  public async Task TheWorkerRequiresAnExplicitSolver(params string[] arguments) {
    var (code, output) = await RunWorker(arguments, JsonSerializer.Serialize(Request("P", "procedure P() { check true }")) + "\n");
    Assert.Equal(2, code);
    Assert.Equal("", output);
  }

  // The positive control for the option checks: each option given once is accepted.
  [Fact]
  public async Task EachOptionOnceIsAccepted() {
    var command = Worker(["--rlimit", "100000000", "--goal-deadline-seconds", "60"], B3Fixtures.Z3);
    Assert.Equal(Outcome.Proved, await Verify("P", "procedure P() { check true }", command));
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

  // Issue 794 (https://github.com/erniecohen/dafny/issues/794): a killed Dafny kills nothing, so the worker notices
  // that its input has ended, and stops itself and its solver.

  /// <summary>
  /// A worker that is busy, and the arguments of the solver that says so in a file: the solver hangs at the first check,
  /// with a child of its own, or it has answered the only one, and B3 is exploring 2^60 paths after it.
  /// </summary>
  private static (string Source, WorkerCommand Worker) Busy(bool computing, string pids) {
    var after = computing ? string.Concat(Enumerable.Repeat(" choose { } or { }", 60)) : "";
    return ($"procedure P() {{ check true{after} }}",
      Worker([], B3Fixtures.Dotnet, B3Fixtures.TestDll, computing ? "smt-pid-after-check" : "smt-tree", pids));
  }

  /// <summary>The processes the solver names in the file, once it has, and the worker that started the solver.</summary>
  private static async Task<List<int>> SolverAndWorker(string file) {
    using var wait = new CancellationTokenSource(TimeSpan.FromMinutes(2));
    string text;
    while ((text = await File.ReadAllTextAsync(file, wait.Token)).Length == 0) { await Task.Delay(20, wait.Token); }
    var pids = text.Split(',').Select(int.Parse).ToList();
    if (!OperatingSystem.IsWindows()) {
      using var ps = Process.Start(new ProcessStartInfo("ps") { RedirectStandardOutput = true }
        .WithArguments(["-o", "ppid=", "-p", $"{pids[0]}"]))!;
      pids.Add(int.Parse((await ps.StandardOutput.ReadToEndAsync(wait.Token)).Trim()));
      Assert.True(pids[^1] > 1);
    }
    return pids;
  }

  /// <summary>Runs <paramref name="test"/> on a file for process ids, and stops what is left of those processes.</summary>
  private static async Task WithPids(Func<string, List<int>, Task> test) {
    var file = Path.GetTempFileName();
    var pids = new List<int>();
    try {
      await test(file, pids);
    } finally {
      foreach (var pid in pids) {
        try { using var left = Process.GetProcessById(pid); left.Kill(); } catch (Exception) { /* As it should be. */ }
      }
      File.Delete(file);
    }
  }

  private static void AssertAllExited(List<int> pids) {
    Assert.NotEmpty(pids);
    foreach (var pid in pids) { Assert.True(Exited(pid, 20000), $"process {pid} is still running"); }
  }

  [Theory]
  [InlineData(false, false)]
  [InlineData(true, false)]
  [InlineData(false, true)]
  [InlineData(true, true)]
  public Task NothingOutlivesAKilledClient(bool computing, bool reuse) => WithPids(async (file, pids) => {
    var (source, worker) = Busy(computing, file);
    var dll = B3Fixtures.TestDll;
    var starts = Path.GetTempFileName();
    try {
      if (reuse) {
        worker = Worker([], B3Fixtures.Dotnet, dll, "smt-second-start", starts,
          computing ? "pid-after-check" : "tree", file);
      }
      using var client = Process.Start(new ProcessStartInfo(B3Fixtures.Dotnet) { UseShellExecute = false }
        .WithArguments([dll, reuse ? "reuse-client" : "client", source, worker.Executable, .. worker.Arguments]))!;
      try {
        pids.AddRange(await SolverAndWorker(file));
        // The control: they run for as long as the client does.
        Assert.False(client.WaitForExit(500));
        foreach (var pid in pids) { Assert.False(Exited(pid, 0), $"process {pid} has already exited"); }
      } finally {
        if (!client.HasExited) { client.Kill(); } // Leave its descendants to react to EOF.
      }
      AssertAllExited(pids);
    } finally {
      File.Delete(starts);
    }
  });

  /// <summary>What ends a run early leaves no result: neither the end of the input, nor a second request.</summary>
  [Theory]
  [InlineData(false, false)]
  [InlineData(false, true)]
  [InlineData(true, false)]
  [InlineData(true, true)]
  public Task ARunCutShortReportsNoResult(bool computing, bool secondRequest) => WithPids(async (file, pids) => {
    var (source, command) = Busy(computing, file);
    using var worker = Process.Start(new ProcessStartInfo(command.Executable) {
      UseShellExecute = false, RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true
    }.WithArguments(command.Arguments))!;
    try {
      var error = worker.StandardError.ReadToEndAsync();
      var request = Request("P", source) with { ReportProgress = true };
      var input = worker.StandardInput.BaseStream;
      await Protocol.WriteAsync(input, request, CancellationToken.None);
      pids.AddRange(await SolverAndWorker(file));
      if (computing) {
        var frame = await Protocol.ReadAsync<Response>(worker.StandardOutput.BaseStream, CancellationToken.None);
        Assert.Equal("goal-completed", frame!.Kind);
      }
      Assert.False(worker.WaitForExit(500));
      if (secondRequest) { await Protocol.WriteAsync(input, request, CancellationToken.None); } else { input.Close(); }
      Assert.Equal("", await worker.StandardOutput.ReadToEndAsync().WaitAsync(TimeSpan.FromSeconds(20)));
      Assert.True(worker.WaitForExit(20000));
      Assert.Equal(2, worker.ExitCode);
      Assert.Equal("B3 transport request failed" + Environment.NewLine, await error);
    } finally {
      if (!worker.HasExited) { worker.Kill(entireProcessTree: true); }
    }
    AssertAllExited(pids);
  });

  /// <summary>A cancellation still ends the worker and the solver before the client returns.</summary>
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public Task ACancelledClientLeavesNothingRunning(bool computing) => WithPids(async (file, pids) => {
    var (source, worker) = Busy(computing, file);
    using var cancel = new CancellationTokenSource();
    var run = WorkerClient.VerifyAsync(worker, Request("P", source), TimeSpan.FromMinutes(5), cancel.Token);
    try {
      pids.AddRange(await SolverAndWorker(file));
      Assert.False(run.IsCompleted);
    } finally {
      await cancel.CancelAsync();
      await Assert.ThrowsAnyAsync<OperationCanceledException>(() => run);
    }
    AssertAllExited(pids);
  });

  /// <summary>The worker does not wait for the end of its input: it answers, and exits, while that is open.</summary>
  [Theory]
  [InlineData("check true", Outcome.Proved, 0)]
  [InlineData("check false", Outcome.Failed, 1)]
  public async Task TheWorkerAnswersWhileItsInputIsOpen(string statement, Outcome expected, int exitCode) {
    var request = Request("P", $"procedure P() {{ {statement} }}");
    var (code, output) = await RunWorker(["--protocol-v2", "--solver", B3Fixtures.Z3], JsonSerializer.Serialize(request) + "\n");
    Assert.Equal(exitCode, code);
    var frames = output.Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(frame => JsonDocument.Parse(frame).RootElement).ToList();
    Assert.Equal(["result", "complete"], frames.Select(frame => frame.GetProperty("Kind").GetString()));
    Assert.All(frames, frame => Assert.Equal(expected.ToString(), frame.GetProperty("Outcome").GetString()));
  }

  private static bool Exited(int pid, int milliseconds = 5000) {
    try {
      using var process = Process.GetProcessById(pid);
      return process.WaitForExit(milliseconds);
    } catch (ArgumentException) {
      return true;
    }
  }

  /// <summary>Runs the worker on one input, which stays open until the worker has answered or given up.</summary>
  private static async Task<(int Code, string Output)> RunWorker(string[] arguments, string input) {
    using var worker = Process.Start(new ProcessStartInfo(B3Fixtures.Dotnet) {
      UseShellExecute = false, RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true,
      ArgumentList = { B3Fixtures.WorkerDll }
    }.WithArguments(arguments))!;
    var reading = worker.StandardOutput.ReadToEndAsync();
    try {
      await worker.StandardInput.WriteAsync(input);
      await worker.StandardInput.FlushAsync();
    } catch (IOException) {
      // A worker that rejects its arguments may exit before it reads its input: the exit code decides.
    }
    try {
      await worker.WaitForExitAsync().WaitAsync(TimeSpan.FromMinutes(2));
      return (worker.ExitCode, await reading);
    } finally {
      if (!worker.HasExited) { worker.Kill(entireProcessTree: true); }
      worker.StandardInput.BaseStream.Close();
    }
  }
}

/// <summary>
/// What the worker consumes is the checked snapshot and nothing else: every vendored file matches the
/// provenance manifest, the worker's Dafny project excludes only the three files it names, and no trusted
/// premise (assumption, axiom, disabled or narrowed verification, unchecked termination, or the pinned
/// Expect helper) is in consumed source.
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
    // Everything the worker consumes from the snapshot is listed, so it is hash-checked.
    var listed = files.Select(file => Path.GetFullPath(Path.Combine(Root, "ThirdParty/B3", file.GetProperty("path").GetString()!))).ToHashSet();
    var vendored = Path.GetFullPath(Path.Combine(Root, "ThirdParty/B3")) + Path.DirectorySeparatorChar;
    var consumed = ConsumedSource().Select(Path.GetFullPath).Where(file => file.StartsWith(vendored)).ToList();
    Assert.True(consumed.Count > 30, "the worker consumes the snapshot's source");
    Assert.All(consumed, file => Assert.True(listed.Contains(file), $"{file} is consumed but not in UPSTREAM.json"));
  }

  [Fact]
  public void ConsumedSourceHasNoTrustedPremise() {
    var consumed = ConsumedSource().ToList();
    Assert.True(consumed.Count > 30, "the worker consumes the snapshot's source");
    foreach (var file in consumed) {
      var lines = File.ReadAllLines(file);
      for (var i = 0; i < lines.Length; i++) {
        Assert.False(IsTrustedPremise(lines[i]), $"{file}:{i + 1}: {lines[i].Trim()}");
      }
    }
  }

  // Tokens, not spellings: any spacing inside an attribute, and attributes that turn verification off
  // or narrow it ({:verify false}, @Verify(false), {:only}), which Dafny accepts without a warning.
  private static readonly Regex Premise = new(
    @"\bassume\b|\{\s*:\s*(axiom|verify|only|termination)\b|@(Axiom|Verify|VerifyOnly|Only|AssumeCrossModuleTermination)\b|\bdecreases\s*\*|\bExpect\s*\(");

  private static string Code(string line) => Regex.Replace(line, @"""(?:[^""\\]|\\.)*""", "\"\"").Split("//")[0];

  internal static bool IsTrustedPremise(string line) => Premise.IsMatch(Code(line));

  internal static bool IsExtern(string line) => Regex.IsMatch(Code(line), @"\{\s*:\s*extern\b|@Extern\b");

  [Theory]
  [InlineData("lemma {:verify false} L() ensures false {}", true)]
  [InlineData("lemma @Verify(false) L() ensures false {}", true)]
  [InlineData("@Verify(false) lemma L() ensures false {}", true)]
  [InlineData("lemma { :axiom } L() ensures false", true)]
  [InlineData("lemma {:axiom} L() ensures false", true)]
  [InlineData("@Axiom lemma L() ensures false", true)]
  [InlineData("method {:only} M() {}", true)]
  [InlineData("function {:termination false} F(): int", true)]
  [InlineData("  assume x;", true)]
  [InlineData("  assume{:axiom} x;", true)]
  [InlineData("method M() decreases * {}", true)]
  [InlineData("var b := Expect(x, \"m\");", true)]
  [InlineData("T(\"assume\").e_I(parseExpr)", false)]
  [InlineData("case Assume(cond) =>", false)]
  [InlineData("// assume nothing", false)]
  [InlineData("lemma L() ensures true {}", false)]
  [InlineData("var assumed := 1;", false)]
  public void ThePremiseScanMatchesTokens(string line, bool premise) {
    Assert.Equal(premise, IsTrustedPremise(line));
  }

  [Theory]
  [InlineData("method {:extern} M()", true)]
  [InlineData("method {:extern \"Name\"} M()", true)]
  [InlineData("class { : extern \"N\", \"M\" } C", true)]
  [InlineData("@Extern(\"N\") method M()", true)]
  [InlineData("method External()", false)]
  public void TheNativeScanMatchesTokens(string line, bool native) {
    Assert.Equal(native, IsExtern(line));
  }

  [Fact]
  public void OnlyTheProcessHandleIsNative() {
    var externs = ConsumedSource().SelectMany(file => File.ReadAllLines(file)
      .Where(IsExtern).Select(line => (file, line.Trim()))).ToList();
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
