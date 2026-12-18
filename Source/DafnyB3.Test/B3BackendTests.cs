using System.Diagnostics;
using System.Text.RegularExpressions;
using Xunit;

namespace DafnyB3;

/// <summary>
/// The experimental B3 backend end to end: <c>dafny verify --verification-backend b3</c> lowers the shared
/// Boogie translation of real Dafny methods, the prelude included, and proves it through the B3 worker and
/// the pinned Z3. Each test runs the built driver out of process, as a user would.
/// </summary>
public class B3BackendTests {
  public const string ProverMarkerVariable = "DAFNYB3_TEST_NATIVE_PROVER_MARKER";

  private const string Provable = """
    method Inc(x: int) returns (y: int)
      requires x >= 0
      ensures y > x
    {
      y := x + 1;
      assert y >= 1;
    }
    function Double(x: int): int { 2 * x }
    method UseDouble(a: int) returns (b: int)
      ensures b == Double(a)
    {
      b := a + a;
    }
    method Abs(x: int) returns (y: int)
      ensures y >= 0
      ensures y == x || y == -x
    {
      if x < 0 { y := -x; } else { y := x; }
    }
    method Max(a: int, b: int) returns (m: int)
      ensures m >= a && m >= b
    {
      if a < b { return b; }
      m := a;
    }
    method Half(x: int) returns (y: int)
      requires x % 2 == 0
      ensures y + y == x
    {
      y := x / 2;
    }
    method GoodCaller(n: nat) returns (r: int)
      ensures r == n
    {
      r := Half(2 * n);
    }
    """;

  private const string FalsePostcondition = """
    method Dec(x: int) returns (y: int)
      ensures y > x
    {
      y := x - 1;
    }
    """;

  private const string FailingPrecondition = """
    method Half(x: int) returns (y: int)
      requires x % 2 == 0
      ensures y + y == x
    {
      y := x / 2;
    }
    method Caller(n: int) returns (r: int) {
      r := Half(n);
    }
    """;

  private const string FalseAssertion = """
    method Reachable(x: int) {
      if x > 0 { assert x > 1; }
    }
    """;

  /// <summary>
  /// Each fails, and would verify if the lowering skipped an early return or a havoc, except the last,
  /// which verifies by the where clause of the havocked nat.
  /// </summary>
  /// <summary>
  /// The heap, a global variable of a modeled sort since P5: reads through calls, whose frame havocs the heap and whose
  /// free frame condition, read with <c>old</c> as the heap before the call, keeps what the callee may not modify;
  /// <c>old</c> in a method's own postcondition reads the heap on entry. The last two fail.
  /// </summary>
  private const string HeapCalls = """
    class C { var f: int }
    method Get(c: C) returns (x: int)
      ensures x == c.f
    {
      x := c.f;
    }
    method UseGet(c: C, d: C) returns (y: int)
      ensures y == c.f + d.f
    {
      var a := Get(c);
      var b := Get(d);
      y := a + b;
    }
    method OldGet(c: C) returns (y: int)
      ensures y == old(c.f)
    {
      y := Get(c);
    }
    method WrongGet(c: C) returns (y: int)
      ensures y == c.f + 1
    {
      y := Get(c);
    }
    method NoVacuity(c: C) {
      var a := Get(c);
      assert false;
    }
    """;

  /// <summary>
  /// Frames (P5 M2): Dafny's modifies and reads frames are lambdas that read the heap, now captured in the state
  /// where each frame is evaluated. Checks inside and outside a frame, on assignments, calls, forall statements,
  /// sets of objects, fresh and unchanged, reads frames, two-state functions, and a vacuity control.
  /// </summary>
  private const string HeapFrames = """
    class C {
      var f: int
    }
    method SetF(c: C) modifies c ensures c.f == 1 { c.f := 1; }
    method SetBoth(c: C, d: C) requires c != d modifies c, d ensures c.f == 2 && d.f == 3 { c.f := 2; d.f := 3; }
    method OutsideFrame(c: C, d: C) modifies c { d.f := 1; }
    method CallOutsideFrame(c: C, d: C) modifies c { SetF(d); }
    method CallInsideFrame(c: C, d: C) modifies c, d { SetF(d); SetF(c); }
    method Unchanged(c: C, d: C) requires c != d modifies c ensures d.f == old(d.f) && unchanged(d) { c.f := 5; }
    method UnchangedWrong(c: C, d: C) modifies c ensures d.f == old(d.f) { c.f := 5; }
    method Alloc() returns (c: C) ensures fresh(c) && c.f == 0 { c := new C; c.f := 0; }
    method SetAll(s: set<C>) modifies s ensures forall c :: c in s ==> c.f == 1 { forall c | c in s { c.f := 1; } }
    method SetOne(s: set<C>, c: C) requires c in s modifies s { c.f := 2; }
    method SetOutside(s: set<C>, c: C) modifies s { c.f := 2; }
    function ReadF(c: C): int reads c { c.f }
    function BadRead(c: C, d: C): int reads c { d.f }
    method UseRead(c: C) modifies c ensures ReadF(c) == 1 { c.f := 1; }
    twostate function Delta(c: C): int reads c { c.f - old(c.f) }
    method Inc(c: C) modifies c ensures Delta(c) == 1 { c.f := c.f + 1; }
    method FrameNoVacuity(c: C) modifies c { c.f := 1; assert false; }
    """;

  /// <summary>
  /// Specification well-formedness units (P5): an ill-formed requires, ensures or function precondition fails at
  /// its own site, and its well-formed counterpart verifies.
  /// </summary>
  private const string SpecificationWellFormedness = """
    class C {
      var f: int
    }
    method BadRequires(c: C?) requires c.f > 0 { }
    method GoodRequires(c: C?) requires c != null && c.f > 0 { }
    method BadEnsures(x: int) returns (y: int) ensures 10 / x == y { y := 10 / x; }
    method GoodEnsures(x: int) returns (y: int) requires x != 0 ensures 10 / x == y { y := 10 / x; }
    method OldRead(c: C) modifies c ensures c.f == old(c.f) + 1 { c.f := c.f + 1; }
    function BadFunction(a: int): int requires 10 / a > 0 { a }
    function GoodFunction(a: int): int requires a != 0 && 10 / a > 0 { a }
    function BadFunctionReads(c: C?): int requires c.f > 0 reads c { 0 }
    """;

  /// <summary>
  /// Override units (P5): an override with a weaker postcondition or a stronger precondition than its trait's
  /// fails its override check; a correct override verifies.
  /// </summary>
  private const string Overrides = """
    trait T {
      method M(x: int) returns (y: int) ensures y > x
      method N(x: int) returns (y: int) requires x > 0 ensures y > 0
    }
    class Good extends T {
      method M(x: int) returns (y: int) ensures y > x { y := x + 1; }
      method N(x: int) returns (y: int) ensures y > 0 { y := if x > 0 then x else 1; }
    }
    class WeakerEnsures extends T {
      method M(x: int) returns (y: int) ensures y >= x { y := x; }
      method N(x: int) returns (y: int) requires x > 0 ensures y > 0 { y := x; }
    }
    class StrongerRequires extends T {
      method M(x: int) returns (y: int) ensures y > x { y := x + 1; }
      method N(x: int) returns (y: int) requires x > 1 ensures y > 0 { y := x; }
    }
    """;

  private const string StateChanges = """
    method Early(x: int) returns (y: int)
      ensures y > 0
    {
      if x > 0 { return x; }
      return x;
    }
    method Id(a: int) returns (b: int) ensures b == a { b := a; }
    method CallHavocs() {
      var r := 5;
      r := Id(3);
      assert r == 5;
    }
    method Havoc() {
      var x := 1;
      x := *;
      assert x == 1;
    }
    method HavocNat(start: nat) {
      var n: nat := start;
      n := *;
      assert n >= 1;
    }
    method HavocNatKeepsItsType(start: nat) {
      var n: nat := start;
      n := *;
      assert n >= 0;
    }
    """;

  /// <summary>
  /// Values of Dafny's zero-arity Boogie types (M1 of https://github.com/erniecohen/dafny/issues/121):
  /// datatype values, references, sequences, characters and ORDINAL, the last through the synonym
  /// <c>ORDINAL = Box</c>. Congruence and the datatype axioms hold; a missing premise still fails.
  /// </summary>
  private const string NominalSorts = """
    datatype D = A(x: int) | B
    function F(d: D): int { if d.A? then d.x else 0 }
    method Congruence(d: D, e: D) requires d == e ensures F(d) == F(e) {}
    method NoCongruence(d: D, e: D) ensures F(d) == F(e) {}
    method Construct(n: int) returns (d: D) ensures d.A? && d.x == n && F(d) == n { d := A(n); }
    method WrongField(n: int) returns (d: D) ensures d.A? && d.x == n + 1 { d := A(n); }
    class C { }
    method References(c: C, k: C) requires c == k ensures c == k {}
    method Lengths(s: seq<int>) returns (n: int) requires |s| > 2 ensures n == |s| && n > 1 { n := |s|; }
    method WrongLength(s: seq<int>) ensures |s| > 0 {}
    method Characters(c: char, e: char) requires c == e ensures e == c {}
    method Ordinals(o: ORDINAL, p: ORDINAL) requires o == p ensures p == o {}
    """;

  /// <summary>
  /// A conservative loss: distinctness of <c>unique</c> constants is not modeled, so the constructors of a
  /// datatype are not known to differ. Natively this verifies; under B3 it fails, never the reverse.
  /// </summary>
  [Fact]
  public async Task UniqueConstantsAreNotKnownDistinct() {
    const string source = """
      datatype D = A(x: int) | B
      method Distinct(n: int) ensures A(n) != B {}
      """;
    Assert.EndsWith("1 verified, 0 errors", (await Verify(source, null)).Output.Trim());
    var run = await Verify(source, "b3");
    Assert.Contains("input.dfy(2,42): Error: a postcondition could not be proved on this return path", run.Output);
    Assert.EndsWith("0 verified, 1 error", run.Output.Trim());
  }

  /// <summary>
  /// Expressions of M2 on real Dafny: let-bindings, conditionals and quantifiers over datatype values, and
  /// a function whose result is a datatype.
  /// </summary>
  private const string Expressions = """
    datatype P = P(a: int, b: int)
    function Swap(p: P): P { P(p.b, p.a) }
    method Lets(x: int) returns (y: int) ensures y == (var z := x + 1; z * 2) { y := 2 * x + 2; }
    method WrongLet(x: int) returns (y: int) ensures y == (var z := x + 1; z * 2) { y := 2 * x; }
    method Conditional(p: P) returns (q: P) ensures q == (if p.a < p.b then p else Swap(p)) {
      if p.a < p.b { q := p; } else { q := Swap(p); }
    }
    function G(i: int): int
    method Quantified(p: P) requires forall i: int :: G(i) < p.a ensures G(5) < p.a {}
    method WrongQuantified(p: P) requires exists i: int :: 0 <= i < p.a ensures p.a > 2 {}
    """;

  /// <summary>Vacuity: with the axioms of the nominal sorts in context, <c>assert false</c> still fails.</summary>
  [Fact]
  public async Task AssertFalseFailsUnderTheAxiomsOfTheNominalSorts() {
    const string source = """
      datatype D = A(x: int) | B
      method V(d: D, s: seq<D>, c: char) requires d.A? && |s| > 0 && s[0] == d { assert d.x == d.x; assert false; }
      method W(d: D, s: seq<D>) requires d.A? && |s| > 0 { assume false; assert false; }
      """;
    var run = await Verify(source, "b3");
    Assert.Contains("input.dfy(2,94): Error: assertion might not hold", run.Output);
    Assert.EndsWith("2 verified, 1 error", run.Output.Trim());
    var native = await Verify(source, null);
    Assert.Equal(native.Output, run.Output);
  }

  [Fact]
  public async Task AProvableMethodIsVerified() {
    var run = await Verify(Provable, "b3");
    Assert.Equal(0, run.ExitCode);
    Assert.EndsWith("Dafny program verifier finished with 7 verified, 0 errors", run.Output.Trim());
  }

  [Fact]
  public async Task AFalsePostconditionFailsAtTheReturnAndTheEnsures() {
    var run = await Verify(FalsePostcondition, "b3");
    Assert.Equal(4, run.ExitCode);
    Assert.Contains("input.dfy(3,0): Error: a postcondition could not be proved on this return path", run.Output);
    Assert.Contains("input.dfy(2,12): Related location: this is the postcondition that could not be proved", run.Output);
    Assert.EndsWith("0 verified, 1 error", run.Output.Trim());
  }

  [Fact]
  public async Task AFailingPreconditionPointsAtTheCallAndTheRequires() {
    var run = await Verify(FailingPrecondition, "b3");
    Assert.Equal(4, run.ExitCode);
    Assert.Contains("input.dfy(8,11): Error: a precondition for this call could not be proved", run.Output);
    Assert.Contains("input.dfy(2,17): Related location: this is the precondition that could not be proved", run.Output);
    Assert.EndsWith("2 verified, 1 error", run.Output.Trim());
  }

  [Fact]
  public async Task AReachableFalseAssertionFails() {
    var run = await Verify(FalseAssertion, "b3");
    Assert.Equal(4, run.ExitCode);
    Assert.Contains("input.dfy(2,13): Error: assertion might not hold", run.Output);
  }

  /// <summary>Vacuity: <c>assert false</c> is proved only where <c>assume false</c> precedes it.</summary>
  [Fact]
  public async Task AssertFalseIsProvedOnlyUnderAssumeFalse() {
    var unguarded = await Verify("method V() { assert false; }", "b3");
    Assert.Equal(4, unguarded.ExitCode);
    Assert.Contains("input.dfy(1,13): Error: assertion might not hold", unguarded.Output);
    var guarded = await Verify("method V() { assume {:axiom} false; assert false; }", "b3");
    Assert.Equal(0, guarded.ExitCode);
    Assert.EndsWith("1 verified, 0 errors", guarded.Output.Trim());
  }

  /// <summary>Inside the fragment, the B3 report is the native report, byte for byte.</summary>
  [Theory]
  [InlineData(nameof(Provable))]
  [InlineData(nameof(FalsePostcondition))]
  [InlineData(nameof(FailingPrecondition))]
  [InlineData(nameof(FalseAssertion))]
  [InlineData(nameof(StateChanges))]
  [InlineData(nameof(NominalSorts))]
  [InlineData(nameof(Expressions))]
  [InlineData(nameof(HeapCalls))]
  [InlineData(nameof(HeapFrames))]
  [InlineData(nameof(SpecificationWellFormedness))]
  [InlineData(nameof(Overrides))]
  public async Task InsideTheFragmentTheReportIsTheNativeReport(string name) {
    var source = (string)typeof(B3BackendTests).GetField(name,
      System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Static)!.GetValue(null)!;
    var native = await Verify(source, null);
    var b3 = await Verify(source, "b3");
    Assert.Equal(native.ExitCode, b3.ExitCode);
    Assert.Equal(native.Output, b3.Output);
  }

  /// <summary>The unsigned conversion overwrites the previous assignment to the target.</summary>
  [Fact]
  public async Task ABitVectorConversionOverwritesTheTarget() {
    const string source = """
      method Convert(r: bv8) returns (y: int) {
        y := 0;
        y := r as int;
        assert y == 0;
      }
      """;
    var run = await Verify(source, "b3");
    Assert.Equal(4, run.ExitCode);
    Assert.Contains("input.dfy(4,2): Error: assertion might not hold", run.Output);
  }

  [Fact]
  public async Task ABrokenWorkerIsAToolError() {
    var notAWorker = Path.Combine(Path.GetTempPath(), $"b3-not-a-worker-{Guid.NewGuid():N}.dll");
    try {
      File.WriteAllText(notAWorker, "not an assembly");
      var run = await Verify(FalsePostcondition.Replace("y > x", "y < x"), "b3", ["--b3-worker", notAWorker]);
      Assert.NotEqual(0, run.ExitCode);
      Assert.Contains("(ToolError: the worker failed", run.Output);
      Assert.EndsWith("0 verified, 0 errors, 1 solver exceptions", run.Output.Trim());
    } finally {
      File.Delete(notAWorker);
    }
  }

  /// <summary>A construct outside the fragment is explicit non-success, never a verified implementation.</summary>
  [Fact]
  public async Task AnUnsupportedConstructIsExplicitNonSuccess() {
    const string source = """
      method Hide(n: nat) returns (s: int) {
        s := 0;
        hide *;
        while false {}
        s := 1;
      }
      class C { var f: int }
      method Heap(c: C) modifies c ensures c.f == 1 { c.f := 1; }
      method Jump(n: nat) returns (s: int) ensures n == 0 ==> s == 0 {
        s := 0;
        label L: { if n == 0 { break L; } s := 1; }
      }
      """;
    var native = await Verify(source, null);
    Assert.Equal(0, native.ExitCode);
    // Hide, Jump, and Heap's well-formedness and correctness: four implementations.
    Assert.EndsWith("4 verified, 0 errors", native.Output.Trim());
    var run = await Verify(source, "b3");
    Assert.NotEqual(0, run.ExitCode);
    Assert.Contains("input.dfy(1,7): Error: The B3 backend does not support Hide (correctness): the implementation combines hide/reveal with a loop", run.Output);
    // A break out of a labeled statement is a goto, lowered since P6 M2.
    Assert.DoesNotContain("support Jump", run.Output);
    // The heap is a global variable of a modeled sort, [ref][Field]Box, so since P5 the postcondition, which reads it
    // after the update, is lowered and proved.
    Assert.DoesNotContain("input.dfy(8,46)", run.Output);
    // $Is is specialized at ref, so the where clause that makes c non-null is kept and the null checks verify.
    Assert.DoesNotContain("target object might be null", run.Output);
    // The modifies frame is a lambda that reads the heap; since P5 M2 it captures the heap where it is evaluated, so
    // the frame check is proved.
    Assert.DoesNotContain("modifies clause", run.Output);
    // Heap's well-formedness and correctness, and Jump, verify; Hide is unsupported.
    Assert.EndsWith("3 verified, 0 errors, 1 solver exceptions", run.Output.Trim());
  }

  /// <summary>
  /// Every selected implementation is one B3 work item with one verdict, and selection is the native one:
  /// with a symbol filter, and with a method the fragment supports beside one it does not.
  /// </summary>
  [Fact]
  public async Task EverySelectedWorkUnitIsAccountedFor() {
    var all = await Verify(Provable, "b3");
    Assert.EndsWith("7 verified, 0 errors", all.Output.Trim());
    var native = await Verify(Provable, null);
    Assert.EndsWith("7 verified, 0 errors", native.Output.Trim());
    var filtered = await Verify(Provable, "b3", ["--filter-symbol", "Max"]);
    Assert.EndsWith("1 verified, 0 errors", filtered.Output.Trim());
    // Boogie's own selection, which only the backend applies.
    var procedures = await Verify(Provable, "b3", ["--boogie", "-proc:*Max*"]);
    Assert.EndsWith("1 verified, 0 errors", procedures.Output.Trim());
    // Three implementations, natively one verified and two errors: one verdict each.
    const string mixed = FalsePostcondition + "\nmethod Hide(n: nat) { hide *; while false {} assert n >= 0; }\nmethod Ok() ensures 1 > 0 {}\n";
    Assert.EndsWith("2 verified, 1 error", (await Verify(mixed, null)).Output.Trim());
    Assert.EndsWith("1 verified, 1 error, 1 solver exceptions", (await Verify(mixed, "b3")).Output.Trim());
  }

  /// <summary>
  /// The B3 path never runs Boogie's VC generation or prover: with a native prover that fails every proof,
  /// B3 still verifies and the prover is never asked; the default backend asks it and fails.
  /// </summary>
  [Fact]
  public async Task TheB3PathNeverRunsTheNativeProver() {
    var marker = Path.Combine(Path.GetTempPath(), $"b3-native-prover-{Guid.NewGuid():N}");
    try {
      var fakeProver = Path.Combine(AppContext.BaseDirectory, OperatingSystem.IsWindows() ? "DafnyB3.Test.exe" : "DafnyB3.Test");
      var b3 = await Verify(Provable, "b3", ["--solver-path", fakeProver], marker);
      Assert.Equal(0, b3.ExitCode);
      Assert.EndsWith("7 verified, 0 errors", b3.Output.Trim());
      Assert.False(File.Exists(marker), "the native prover was asked to prove");
      var native = await Verify(Provable, null, ["--solver-path", fakeProver], marker);
      Assert.NotEqual(0, native.ExitCode);
      Assert.True(File.Exists(marker), "the control did not reach the native prover");
    } finally {
      File.Delete(marker);
    }
  }

  [Fact]
  public async Task TheBackendIsOptInAndRejectsWhatItCannotHonor() {
    var noWorker = await Run(["verify", "x.dfy", "--verification-backend", "b3"], null);
    Assert.Contains("--verification-backend b3 requires --b3-worker", noWorker.Output);
    var missing = await Run(["verify", "x.dfy", "--verification-backend", "b3", "--b3-worker",
      Path.Combine(Path.GetTempPath(), $"b3-missing-{Guid.NewGuid():N}.dll")], null);
    Assert.Contains("--verification-backend b3 requires --b3-worker, the path of an existing B3 worker", missing.Output);
    var stray = await Run(["verify", "x.dfy", "--b3-worker", B3Fixtures.WorkerDll], null);
    Assert.Contains("--b3-worker and --b3-solver require --verification-backend b3", stray.Output);
    var logging = await Run(["verify", "x.dfy", "--verification-backend", "b3", "--b3-worker", B3Fixtures.WorkerDll,
      "--log-format", "csv"], null);
    Assert.Contains("--verification-backend b3 cannot be combined with --log-format", logging.Output);
    var position = await Run(["verify", "x.dfy", "--verification-backend", "b3", "--b3-worker", B3Fixtures.WorkerDll,
      "--filter-position", "x.dfy:3"], null);
    Assert.Contains("--verification-backend b3 cannot be combined with --filter-position", position.Output);
  }

  private static async Task<(int ExitCode, string Output)> Verify(string source, string? backend,
    IEnumerable<string>? extra = null, string? proverMarker = null) {
    var directory = Directory.CreateTempSubdirectory("b3-backend-");
    try {
      File.WriteAllText(Path.Combine(directory.FullName, "input.dfy"), source.ReplaceLineEndings("\n") + "\n");
      var arguments = new List<string> { "verify", "input.dfy", "--use-basename-for-filename", "--cores", "2" };
      extra = extra?.ToList() ?? [];
      if (!extra.Contains("--solver-path")) { arguments.AddRange(["--solver-path", B3Fixtures.Z3]); }
      if (backend != null) {
        arguments.AddRange(["--verification-backend", backend, "--b3-solver", B3Fixtures.Z3]);
        if (!extra.Contains("--b3-worker")) { arguments.AddRange(["--b3-worker", B3Fixtures.WorkerDll]); }
      }
      arguments.AddRange(extra);
      return await Run(arguments, directory.FullName, proverMarker);
    } finally {
      directory.Delete(true);
    }
  }

  private static async Task<(int ExitCode, string Output)> Run(IEnumerable<string> arguments, string? directory,
    string? proverMarker = null) {
    var info = new ProcessStartInfo(B3Fixtures.Dotnet) {
      RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false,
      WorkingDirectory = directory ?? Path.GetTempPath()
    }.WithArguments([Driver, .. arguments]);
    if (proverMarker != null) { info.Environment[ProverMarkerVariable] = proverMarker; }
    using var process = Process.Start(info)!;
    var output = process.StandardOutput.ReadToEndAsync();
    var error = process.StandardError.ReadToEndAsync();
    using var deadline = new CancellationTokenSource(TimeSpan.FromMinutes(10));
    await process.WaitForExitAsync(deadline.Token);
    return (process.ExitCode, Regex.Replace(await output + await error, @"\r\n", "\n"));
  }

  private static string Driver => Path.Combine(B3Fixtures.RepositoryRoot, "Binaries", "net10.0", "DafnyDriver.dll");
}
