using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Xml.Linq;
using Xunit;

namespace DafnyB3;

/// <summary>
/// The experimental B3 backend end to end: <c>dafny verify --verification-backend b3</c> lowers the shared
/// Boogie translation of real Dafny methods, the prelude included, and proves it through the B3 worker and
/// the pinned Z3. Each test runs the built driver out of process, as a user would.
/// </summary>
public class B3BackendTests {
  public const string ProverMarkerVariable = "DAFNYB3_TEST_NATIVE_PROVER_MARKER";
  public const string WorkerProbeVariable = "DAFNYB3_TEST_WORKER_PROBE";

  /// <summary>
  /// The imported and opaque definition matrix (issue 125): a definition from an imported module, declared with
  /// `opaque`, with `{:opaque}`, or transparent, used from a lemma and from a method, through a direct or an
  /// inherited import that is opened or not and abstract or not. Each member has a positive control (a reveal
  /// proves the definition), a vacuity control (a reachable `assert false` after it), a negative control (a hide,
  /// or a wrong value) and a context-leakage control (a reveal in an inner block does not reach a check after a
  /// hide). Native and B3 fail exactly the same assertions.
  /// </summary>
  [Theory]
  [InlineData(false, false, false)]
  [InlineData(false, false, true)]
  [InlineData(false, true, false)]
  [InlineData(false, true, true)]
  [InlineData(true, false, false)]
  [InlineData(true, false, true)]
  [InlineData(true, true, false)]
  [InlineData(true, true, true)]
  public async Task ImportedDefinitionVisibility(bool refines, bool abstractImport, bool opened) {
    var opening = opened ? "opened " : "";
    var qualifier = opened ? "" : "I.";
    var kind = abstractImport ? "abstract module" : "module";
    var import = $"import {opening}I {(abstractImport ? ":" : "=")} Definitions";
    // In a concrete refinement, bind an inherited abstract import. In an abstract refinement,
    // inherit it unchanged. A direct client declares the import itself.
    var parent = refines ? $"abstract module Parent {{ import {opening}I : Definitions }}" : "";
    var inheritance = refines ? " refines Parent" : "";
    var clientImport = refines && abstractImport ? "" : import;
    var members = from caller in new[] { "lemma", "method" }
      from spelling in new[] { "Keyword", "Attribute", "Transparent" }
      let function = qualifier + spelling
      select $$"""
        {{caller}} {:isolate_assertions} {{caller}}_{{spelling}}(mode: int, i: int, j: int) {
          if mode == 0 {
            reveal {{function}}();
            assert {{function}}(i) == i + 5;
            assert false; // fails
          } else if mode == 1 {
            hide {{function}};
            assert {{function}}(i) == i + 5; // fails
          } else if mode == 2 {
            reveal {{function}}();
            assert {{function}}(i) == i + 6; // fails
          } else {
            {
              reveal {{function}}();
              assert {{function}}(i) == i + 5;
            }
            hide {{function}};
            assert {{function}}(j) == j + 5; // fails
          }
        }
        """;
    var source = $$"""
      module Definitions {
        export reveals Keyword, Attribute, Transparent
        opaque function Keyword(x: int): int { x + 5 }
        function {:opaque} Attribute(x: int): int { x + 5 }
        function Transparent(x: int): int { x + 5 }
      }
      {{parent}}
      {{kind}} Client{{inheritance}} {
        {{clientImport}}
        {{string.Join("\n", members)}}
      }
      """;
    var expectedLines = source.Split('\n').Select((line, index) => (line, index))
      .Where(item => item.line.EndsWith("// fails", StringComparison.Ordinal))
      .Select(item => item.index + 1).ToArray();
    Assert.Equal(24, expectedLines.Length);
    foreach (var backend in new[] { null, "b3" }) {
      var (exit, output) = await Verify(source, backend, ["--standard-libraries:false", "--show-snippets:false"]);
      Assert.True(exit == 4, output);
      // Native counts each isolated assertion batch; B3 counts a member verified only when all its checks are.
      Assert.EndsWith(backend == null ? " 12 verified, 24 errors" : " 0 verified, 24 errors", output.Trim());
      var actualLines = Regex.Matches(output, @"input\.dfy\((\d+),\d+\): Error: assertion might not hold")
        .Select(match => int.Parse(match.Groups[1].Value)).Order().ToArray();
      Assert.Equal(expectedLines, actualLines);
    }
  }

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
  /// Distinctness of <c>unique</c> constants is modeled (https://github.com/erniecohen/dafny/issues/771), so the
  /// constructors of a datatype are known to differ, as natively. Control: two values of the datatype may be equal.
  /// </summary>
  [Fact]
  public async Task UniqueConstantsAreKnownDistinct() {
    const string source = """
      datatype D = A(x: int) | B
      method Distinct(n: int) ensures A(n) != B {}
      method MayBeEqual(d: D, e: D) ensures d != e {}
      """;
    var native = await Verify(source, null);
    Assert.Matches(@"input\.dfy\(3,\d+\): Error: a postcondition could not be proved on this return path", native.Output);
    Assert.EndsWith("1 verified, 1 error", native.Output.Trim());
    Assert.Equal(native.Output, (await Verify(source, "b3")).Output);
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

  [Theory]
  [InlineData("if c { z := 1; } else { z := 0; }")]
  [InlineData("if c { z := 0; } else { z := 1; }")]
  [InlineData("if c { return 0; } else { z := 1; }")]
  [InlineData("if c { return 1; } else { z := 0; }")]
  public async Task APostconditionFailureUsesTheFailingReturnToken(string body) {
    var source = $$"""
      method M(c: bool) returns (z: int)
        ensures z == 0
      {
        {{body}}
      }
      """;
    string[] options = ["--relax-definite-assignment", "--standard-libraries:false", "--show-snippets:false", "--cores:1"];
    var native = await Verify(source, null, options);
    Assert.Equal(4, native.ExitCode);
    Assert.Contains("a postcondition could not be proved on this return path", native.Output);
    Assert.Equal(native, await Verify(source, "b3", options));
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
      method Hide(n: nat) decreases * {
        var k := n;
        while true decreases * {
          assert n >= 0;
          if k == 7 { while k > 0 decreases * { k := k - 1; } }
      } }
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
    Assert.Contains("input.dfy(1,7): Error: The B3 backend does not support Hide (correctness): a back edge jumps to the block anon0, which is not the head of a loop", run.Output);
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
    var nativeFiltered = await Verify(Provable, null, ["--filter-symbol", "Max"]);
    Assert.Equal(nativeFiltered, filtered);
    // Three implementations, natively one verified and two errors: one verdict each.
    const string mixed = FalsePostcondition + "\n" + OutsideTheFragment + "\nmethod Ok() ensures 1 > 0 {}\n";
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
    Assert.NotEqual(0, noWorker.ExitCode);
    var missing = await Run(["verify", "x.dfy", "--verification-backend", "b3", "--b3-worker",
      Path.Combine(Path.GetTempPath(), $"b3-missing-{Guid.NewGuid():N}.dll")], null);
    Assert.Contains("--verification-backend b3 requires --b3-worker, the path of an existing B3 worker", missing.Output);
    Assert.NotEqual(0, missing.ExitCode);
    var stray = await Run(["verify", "x.dfy", "--b3-worker", B3Fixtures.WorkerDll], null);
    Assert.Contains("--b3-worker and --b3-solver require --verification-backend b3", stray.Output);
    var position = await Run(["verify", "x.dfy", "--verification-backend", "b3", "--b3-worker", B3Fixtures.WorkerDll,
      "--filter-position", "x.dfy:3"], null);
    Assert.Contains("--verification-backend b3 cannot be combined with --filter-position", position.Output);
  }


  [Theory]
  [InlineData("--boogie", "/proc:Absent")]
  [InlineData("--solver-option", "O:smt.arith.solver=6")]
  [InlineData("--solver-plugin")]
  [InlineData("--solver-option-help")]
  [InlineData("--legacy-allow-unsound-bv-solver")]
  [InlineData("--isolate-assertions")]
  [InlineData("--error-limit", "1")]
  [InlineData("--solver-log", "probe")]
  [InlineData("--legacy-boogie-library-check")]
  [InlineData("--bprint", "probe")]
  [InlineData("--sprint", "probe")]
  [InlineData("--pprint", "probe")]
  [InlineData("--extract-counterexample")]
  [InlineData("--verification-coverage-report", "probe")]
  [InlineData("--no-timestamp-for-coverage-report")]
  [InlineData("--warn-contradictory-assumptions")]
  [InlineData("--warn-redundant-assumptions")]
  [InlineData("--suggest-proof-refactoring")]
  [InlineData("--analyze-proofs")]
  [InlineData("--verification-cache", "probe")]
  [InlineData("--verification-cache-solver-digest", "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef")]
  [InlineData("--cache-partition", "probe")]
  [InlineData("--cache-partition-budget", "1")]
  [InlineData("--cache-size-cap", "1")]
  [InlineData("--cache-orphan-days", "1")]
  [InlineData("--resolution-cache")]
  [InlineData("--resolution-cache-check")]
  [InlineData("--emit-uncompilable-code")]
  [InlineData("--persistent-translation")]
  [InlineData("--persistent-ide-reports")]
  [InlineData("--persistent-counterexamples")]
  [InlineData("--persistent-translation-audit")]
  [InlineData("--release-cache-recordings")]
  [InlineData("--translation-cache")]
  [InlineData("--translation-global-inputs")]
  [InlineData("--optimize-translation-copy")]
  [InlineData("--translation-workers", "2")]
  [InlineData("--translation-workers-stress", "1")]
  [InlineData("--ready-module-verification")]
  [InlineData("--filter-position", "input.dfy:1")]
  [InlineData("--filter-position-batch", "input.dfy:1")]
  [InlineData("--performance-stats", "1")]
  public async Task UnsupportedOptionsFailBeforeVerification(string option, string? value = null) {
    if (option == "--solver-plugin") {
      value = B3Fixtures.WorkerDll;
    }
    var run = await Run(["verify", "input.dfy", "--verification-backend", "b3",
      "--b3-worker", B3Fixtures.WorkerDll, option, .. value == null ? Array.Empty<string>() : [value]], null);
    Assert.Equal(1, run.ExitCode);
    Assert.Contains($"--verification-backend b3 cannot be combined with {option}", run.Output);
    Assert.DoesNotContain("verified,", run.Output);
  }

  [Theory]
  [InlineData("measure-complexity")]
  [InlineData("generate-tests", "Block")]
  [InlineData("find-dead-code")]
  public async Task UnsupportedCommandsRejectDirectAndProjectSelection(string command, string? mode = null) {
    using var files = new ProjectFixture();
    string[] prefix = mode == null ? [command] : [command, mode];
    var direct = await Run([.. prefix, "input.dfy", "--verification-backend", "b3"], files.Path);
    Assert.Equal(1, direct.ExitCode);
    Assert.Contains($"dafny {command} does not support --verification-backend b3", direct.Output);
    var project = await Run([.. prefix, "dfyconfig.toml"], files.Path);
    Assert.Equal(direct, project);
  }

  /// <summary>
  /// A command that never verifies takes a project that selects B3 as it takes a native one. The worker does not exist,
  /// and the program does not verify, so either verifier would show.
  /// </summary>
  [Theory]
  [InlineData("resolve", "dfyconfig.toml")]
  [InlineData("audit", "dfyconfig.toml")]
  [InlineData("format", "--check", "dfyconfig.toml")]
  [InlineData("doc", "dfyconfig.toml", "--output", "pages")]
  [InlineData("extract", "Source", "extracted.bpl", "dfyconfig.toml")]
  [InlineData("cache", "status", "dfyconfig.toml", "--cache-dir", "cache")]
  public async Task ACommandThatNeverVerifiesTakesAB3Project(params string[] arguments) {
    using var files = new ProjectFixture("module Source { method M() { assert false; } }\n");
    files.WriteProject("boogie", worker: false);
    var native = await Run(arguments, files.Path);
    Assert.Equal(0, native.ExitCode);
    files.WriteProject("b3", "b3-worker = \"absent-worker.dll\"");
    Assert.Equal(native, await Run(arguments, files.Path));
    // Control: a command that verifies refuses the same project.
    var verify = await Run(["verify", "dfyconfig.toml"], files.Path);
    Assert.Equal(1, verify.ExitCode);
    Assert.Contains("requires --b3-worker", verify.Output);
  }

  /// <summary>
  /// The project dependency of a command that never verifies: resolve and audit do not verify it either, and take it.
  /// The others would build its library, which needs a verification, so they refuse one that selects B3.
  /// </summary>
  [Theory]
  [InlineData(true, "resolve", "input.dfy")]
  [InlineData(true, "audit", "input.dfy")]
  [InlineData(false, "format", "--check", "input.dfy")]
  [InlineData(false, "doc", "input.dfy", "--output", "pages")]
  [InlineData(false, "extract", "Root", "extracted.bpl", "input.dfy")]
  public async Task ACommandThatNeverVerifiesBuildsNoB3Dependency(bool accepted, params string[] arguments) {
    using var root = new ProjectFixture(UsesLibrary);
    using var dependency = new ProjectFixture(ProvableLibrary);
    root.WriteProject("b3");
    dependency.WriteProject("b3");
    var library = Path.Combine(dependency.Path, "dfyconfig.toml");
    var run = await Run([.. arguments, "--library", library, "--standard-libraries:false"], root.Path);
    Assert.Equal(accepted, run.ExitCode == 0);
    Assert.Equal(!accepted, run.Output.Contains("Building a project dependency with --verification-backend b3 is unsupported"));
    Assert.DoesNotContain("verified,", run.Output);
    Assert.Empty(Libraries(root, dependency));
  }

  /// <summary>
  /// A native-valid method outside the B3 fragment: the inner loop ends a branch of an if that ends a loop body with no
  /// termination checks, so Boogie sends its break back to the outer loop's statement (see "Gotos" in the backend note).
  /// </summary>
  private const string OutsideTheFragment = """
    method Outside(n: nat) decreases * {
      var k := n;
      while true decreases * {
        assert n >= 0;
        if k == 7 { while k > 0 decreases * { k := k - 1; } }
      }
    }
    """;

  private const string OutsideTheFragmentReason = "which is not the head of a loop";

  private const string Runnable = """
    method Inc(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
    method Main() { var y := Inc(41); print y, "\n"; }
    """;

  private const string Testable = """
    method Inc(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
    method {:test} IncTest() { var y := Inc(41); expect y == 42; }
    """;

  /// <summary>The program of a compiling command, with a false postcondition when "correct" is false.</summary>
  private static string Compilable(string command, bool correct = true) {
    var source = command == "test" ? Testable : Runnable;
    return correct ? source : source.Replace("ensures y == x + 1", "ensures y == x + 2");
  }

  private static string[] CommandPrefix(string command) => command == "translate" ? ["translate", "cs"] : [command];

  private static readonly string[] CompileOptions = ["--use-basename-for-filename", "--standard-libraries:false",
    "--show-snippets:false", "--cores", "2"];

  private static string[] B3Selection(string? worker = null) =>
    ["--verification-backend", "b3", "--b3-solver", B3Fixtures.Z3, "--b3-worker", worker ?? B3Fixtures.WorkerDll];

  /// <summary>Whether the command produced its target: a program, its run, its tests' run or its translation.</summary>
  private static bool Compiled(string command, string directory, string output) => command switch {
    "build" => Directory.GetFiles(directory, "*.dll", SearchOption.AllDirectories).Length != 0,
    "run" => output.Contains("42\n"),
    "test" => output.Contains("PASSED"),
    _ => Directory.GetFiles(directory, "*.cs", SearchOption.AllDirectories).Length != 0
  };

  /// <summary>
  /// Positive and negative controls: under B3, build, run, test and translate prove a correct program and then
  /// compile it, and report a false postcondition with exit 4 and compile nothing. In the B3 fragment both reports
  /// are the native report, byte for byte.
  /// </summary>
  [Theory]
  [InlineData("build")]
  [InlineData("run")]
  [InlineData("test")]
  [InlineData("translate")]
  public async Task CompilingCommandsVerifyWithB3BeforeCompiling(string command) {
    foreach (var correct in new[] { true, false }) {
      using var native = new ProjectFixture(Compilable(command, correct));
      using var b3 = new ProjectFixture(Compilable(command, correct));
      string[] arguments = [.. CommandPrefix(command), "input.dfy", .. CompileOptions, "--solver-path", B3Fixtures.Z3];
      var nativeRun = await Run(arguments, native.Path);
      var b3Run = await Run([.. arguments, .. B3Selection()], b3.Path);
      Assert.Equal(correct ? 0 : 4, b3Run.ExitCode);
      Assert.Equal(nativeRun, b3Run);
      Assert.Contains(correct ? "verified, 0 errors" : "a postcondition could not be proved", b3Run.Output);
      Assert.Equal(correct, Compiled(command, b3.Path, b3Run.Output));
      Assert.Equal(correct, Compiled(command, native.Path, nativeRun.Output));
    }
  }

  /// <summary>
  /// The worker's answer, not a native proof, decides: a worker that fails every obligation stops a correct
  /// program, and one that proves every obligation lets a false one through. Native verification would decide
  /// both the other way, so neither run can have fallen back to it.
  /// </summary>
  [Theory]
  [InlineData("build")]
  [InlineData("run")]
  [InlineData("test")]
  [InlineData("translate")]
  public async Task CompilingCommandsTakeTheB3Verdict(string command) {
    foreach (var correct in new[] { true, false }) {
      using var files = new ProjectFixture(Compilable(command, correct));
      var marker = Path.Combine(files.Path, "native-prover");
      var run = await Run([.. CommandPrefix(command), "input.dfy", .. CompileOptions,
        "--solver-path", B3Fixtures.Z3, .. B3Selection(B3Fixtures.TestDll)], files.Path, marker,
        correct ? "Failed" : "Proved");
      Assert.Equal(correct ? 4 : 0, run.ExitCode);
      Assert.Equal(!correct, Compiled(command, files.Path, run.Output));
      Assert.False(File.Exists(marker));
    }
  }

  /// <summary>
  /// Every non-proof outcome of a compiling command's B3 verification is counted in its summary and its log, exits 4
  /// and compiles nothing.
  /// </summary>
  [Theory]
  [InlineData("Unknown", "Inconclusive", "errors")]
  [InlineData("Timeout", "Timeout", "time out")]
  [InlineData("ToolError", "ToolError", "solver exceptions")]
  [InlineData("ResourceLimit", "ResourceExhaustion", "out of resource")]
  public async Task CompilingCommandsReportEveryNonProof(string reply, string status, string summary) {
    using var files = new ProjectFixture(Runnable);
    var run = await Run(["build", "input.dfy", .. CompileOptions, "--solver-path", B3Fixtures.Z3,
      .. B3Selection(B3Fixtures.TestDll), "--log-format", "json;LogFileName=status.json"], files.Path, workerProbe: reply);
    Assert.Equal(4, run.ExitCode);
    Assert.Contains(summary, run.Output);
    if (reply == "ToolError") {
      Assert.Contains("the worker reported a tool error without a diagnostic", run.Output);
    }
    Assert.False(Compiled("build", files.Path, run.Output));
    // Inc has obligations; Main has none, so the worker is never asked about it.
    var row = Assert.Single(ReadLog(files.Path, "status.json"), candidate => candidate.GetProperty("name").GetString() == "Inc (correctness)");
    Assert.Equal(status, row.GetProperty("outcome").GetString());
  }

  /// <summary>
  /// The override matrix of the compiling commands, with a native-valid program outside the B3 fragment. A
  /// command-line choice overrides the project both ways, and the logs name the backend that ran.
  /// </summary>
  [Theory]
  [InlineData("build")]
  [InlineData("run")]
  [InlineData("test")]
  [InlineData("translate")]
  public async Task CompilingCommandsHonorTheEffectiveBackend(string command) {
    var body = "print 42, \"\\n\";";
    var source = (command == "test" ? $"method {{:test}} T() {{ {body} }}" : $"method Main() {{ {body} }}") + "\n" +
                 OutsideTheFragment;
    string[] project = [.. CommandPrefix(command), "dfyconfig.toml"];

    using (var files = new ProjectFixture(source)) {
      var b3 = await Run([.. project, "--log-format", "json;LogFileName=b3.json"], files.Path);
      Assert.Equal(4, b3.ExitCode);
      Assert.Contains(OutsideTheFragmentReason, b3.Output);
      Assert.False(Compiled(command, files.Path, b3.Output));
      Assert.Equal("Unsupported", Assert.Single(ReadLog(files.Path, "b3.json")).GetProperty("outcome").GetString());
      using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(files.Path, "b3.json")));
      Assert.Equal("b3", document.RootElement.GetProperty("backend").GetString());
    }
    using (var files = new ProjectFixture(source)) {
      var native = await Run([.. project, "--verification-backend", "boogie", "--log-format",
        "json;LogFileName=native.json"], files.Path);
      Assert.Equal(0, native.ExitCode);
      Assert.Contains("1 verified, 0 errors", native.Output);
      Assert.True(Compiled(command, files.Path, native.Output));
      using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(files.Path, "native.json")));
      Assert.False(document.RootElement.TryGetProperty("backend", out _));
    }
    using (var files = new ProjectFixture(source)) {
      files.WriteProject("boogie");
      var b3 = await Run([.. project, "--verification-backend", "b3"], files.Path);
      Assert.Equal(4, b3.ExitCode);
      Assert.Contains(OutsideTheFragmentReason, b3.Output);
      Assert.False(Compiled(command, files.Path, b3.Output));
    }
  }

  /// <summary>A compiling command's B3 log never replaces an existing file, and failing to write it is an error.</summary>
  [Fact]
  public async Task CompilingCommandsNeverOverwriteALog() {
    using var files = new ProjectFixture(Runnable);
    string[] arguments = ["run", "input.dfy", .. CompileOptions, .. B3Selection(), "--log-format", "csv;LogFileName=status.csv"];
    var first = await Run(arguments, files.Path);
    Assert.Equal(0, first.ExitCode);
    var path = Path.Combine(files.Path, "status.csv");
    var contents = File.ReadAllText(path);
    Assert.Contains(",Verified,", contents);
    var second = await Run(arguments, files.Path);
    Assert.Equal(1, second.ExitCode);
    Assert.Contains("'status.csv' already exists", second.Output);
    Assert.DoesNotContain("verified,", second.Output);
    Assert.Equal(contents, File.ReadAllText(path));
  }

  /// <summary>One rejection control for each class of native-only option, on each compiling command.</summary>
  [Theory]
  [InlineData("build", "--boogie", "/proc:Absent")]
  [InlineData("build", "--bprint", "probe.bpl")]
  [InlineData("build", "--extract-counterexample")]
  [InlineData("build", "--suggest-proof-refactoring")]
  [InlineData("build", "--verification-coverage-report", "probe")]
  [InlineData("build", "--isolate-assertions")]
  [InlineData("build", "--progress", "Symbol")]
  [InlineData("run", "--boogie", "/proc:Absent")]
  [InlineData("run", "--progress", "Symbol")]
  [InlineData("test", "--solver-option", "O:smt.arith.solver=6")]
  [InlineData("test", "--warn-redundant-assumptions")]
  [InlineData("translate", "--sprint", "probe.smt2")]
  [InlineData("translate", "--progress", "Symbol")]
  public async Task CompilingCommandsRejectNativeOnlyOptions(string command, string option, string? value = null) {
    using var files = new ProjectFixture(Compilable(command));
    var run = await Run([.. CommandPrefix(command), "input.dfy", .. CompileOptions, .. B3Selection(), option,
      .. value == null ? Array.Empty<string>() : [value]], files.Path);
    Assert.Equal(1, run.ExitCode);
    Assert.Contains($"--verification-backend b3 cannot be combined with {option}", run.Output);
    Assert.DoesNotContain("verified,", run.Output);
    Assert.False(Compiled(command, files.Path, run.Output));
  }

  /// <summary>
  /// A library's modular termination record is completed by verifying its stored program natively, so B3
  /// refuses to build one. A library without the record builds under B3.
  /// </summary>
  [Fact]
  public async Task ALibraryWithAModularTerminationRecordNeedsNativeVerification() {
    using var files = new ProjectFixture("module Lib { function F(x: nat): int { 10 / (x + 1) } }");
    string[] arguments = ["build", "input.dfy", .. CompileOptions, "--target", "lib", .. B3Selection()];
    var recorded = await Run([.. arguments, "--modular-termination"], files.Path);
    Assert.Equal(1, recorded.ExitCode);
    Assert.Contains("cannot build a library with a modular termination record", recorded.Output);
    Assert.DoesNotContain("verified,", recorded.Output);
    Assert.Empty(Directory.GetFiles(files.Path, "*.doo"));
    var plain = await Run(arguments, files.Path);
    Assert.Equal(0, plain.ExitCode);
    Assert.Contains("1 verified, 0 errors", plain.Output);
    Assert.Single(Directory.GetFiles(files.Path, "*.doo"));
  }

  [Fact]
  public async Task ProjectSelectionAndScalarOverridesAreEffective() {
    // A native-valid source outside the B3 fragment distinguishes selection from silent fallback.
    const string source = OutsideTheFragment;
    using var files = new ProjectFixture(source);
    var b3 = await Run(["verify", "dfyconfig.toml"], files.Path);
    Assert.Equal(4, b3.ExitCode);
    Assert.Contains(OutsideTheFragmentReason, b3.Output);
    var discovered = await Run(["verify", "input.dfy", "--find-project"], files.Path);
    Assert.Equal(b3, discovered);
    var native = await Run(["verify", "dfyconfig.toml", "--verification-backend", "boogie"], files.Path);
    Assert.Equal(0, native.ExitCode);
    Assert.EndsWith("1 verified, 0 errors", native.Output.Trim());

    files.WriteProject("boogie");
    var cli = await Run(["verify", "dfyconfig.toml", "--verification-backend", "b3"], files.Path);
    Assert.Equal(b3, cli);
  }

  [Fact]
  public async Task ProjectOptionsAreGatedAfterMerging() {
    using var files = new ProjectFixture();
    files.WriteProject("b3", "boogie = [\"/proc:Absent\"]");
    var raw = await Run(["verify", "dfyconfig.toml", "--boogie", "/proc:Present"], files.Path);
    Assert.Equal(1, raw.ExitCode);
    Assert.Contains("cannot be combined with --boogie", raw.Output);

    files.WriteProject("b3", "isolate-assertions = true");
    var isolation = await Run(["verify", "dfyconfig.toml"], files.Path);
    Assert.Equal(1, isolation.ExitCode);
    Assert.Contains("cannot be combined with --isolate-assertions", isolation.Output);
    var disabled = await Run(["verify", "dfyconfig.toml", "--isolate-assertions:false"], files.Path);
    Assert.Equal(0, disabled.ExitCode);
    Assert.EndsWith("1 verified, 0 errors", disabled.Output.Trim());

  }

  /// <summary>
  /// A project option of another command is ignored, as natively: the invoked command verifies as without it. An off
  /// value of a native-only option of another command is ignored too.
  /// </summary>
  [Theory]
  [InlineData("verify", "no-verify = true")]
  [InlineData("verify", "target = \"js\"\ncoverage-report = \"coverage\"\nverify-on = \"Never\"")]
  [InlineData("verify", "cache-verification = 0")]
  [InlineData("build", "filter-symbol = \"Absent\"")]
  [InlineData("build", "persistent-translation = false")]
  public async Task AProjectOptionOfAnotherCommandIsIgnoredAsNatively(string command, string option) {
    using var files = new ProjectFixture(Runnable);
    string[] arguments = [command, "dfyconfig.toml"];
    files.WriteProject("b3");
    var without = await Run(arguments, files.Path);
    Assert.Equal(0, without.ExitCode);
    Assert.Contains("verified, 0 errors", without.Output);
    files.WriteProject("b3", option);
    Assert.Equal(without, await Run(arguments, files.Path));
    var native = await Run([.. arguments, "--verification-backend", "boogie"], files.Path);
    Assert.Equal(without, native);
    // Vacuity: the program is still verified, and a false one still fails.
    File.WriteAllText(Path.Combine(files.Path, "input.dfy"), Runnable.Replace("ensures y == x + 1", "ensures y == x + 2"));
    Assert.Equal(4, (await Run(arguments, files.Path)).ExitCode);
  }

  /// <summary>An option of no command, and one that only native verification supports, are refused before verification.</summary>
  [Theory]
  [InlineData("verify", "nonsense = true", "unknown project options: nonsense")]
  [InlineData("build", "nonsense = true", "unknown project options: nonsense")]
  [InlineData("verify", "cache-verification = 2", "only native verification supports: cache-verification")]
  [InlineData("build", "persistent-translation = true", "only native verification supports: persistent-translation")]
  [InlineData("build", "filter-position = \"input.dfy:1\"", "only native verification supports: filter-position")]
  public async Task AnUnknownOrNativeOnlyProjectOptionIsRefused(string command, string option, string diagnostic) {
    using var files = new ProjectFixture(Runnable);
    files.WriteProject("b3", option);
    var run = await Run([command, "dfyconfig.toml"], files.Path);
    Assert.Equal(1, run.ExitCode);
    Assert.Contains(diagnostic, run.Output);
    Assert.DoesNotContain("verified,", run.Output);
  }

  [Fact]
  public async Task BatchProgressRequiresNativeVerification() {
    var direct = await Run(["verify", "input.dfy", "--verification-backend", "b3", "--progress", "Batch"], null);
    Assert.Equal(1, direct.ExitCode);
    Assert.Contains("cannot be combined with --progress Batch", direct.Output);

    using var files = new ProjectFixture();
    files.WriteProject("b3", "progress = \"Batch\"");
    var project = await Run(["verify", "dfyconfig.toml"], files.Path);
    Assert.Equal(direct, project);
  }

  /// <summary>A library that native verification proves and B3 does not support: which backend verified it shows.</summary>
  private const string OutsideLibrary = "module Lib { method Outside(n: nat) decreases * { var k := n; while true decreases * " +
    "{ assert n >= 0; if k == 7 { while k > 0 decreases * { k := k - 1; } } } } }";

  private const string ProvableLibrary = "module Lib { function F(): int { 1 } lemma L() ensures F() == 1 {} }";

  private const string UsesLibrary = "module Root { import Lib method M() { Lib.L(); assert Lib.F() == 1; } }";

  /// <summary>An explicit command-line backend; B3 brings its worker, since a project without a backend names none.</summary>
  private static string[] Cli(string? backend) => backend switch {
    null => [],
    "b3" => ["--verification-backend", "b3", "--b3-worker", B3Fixtures.WorkerDll],
    _ => ["--verification-backend", backend]
  };

  /// <summary>The libraries a dependency's build wrote, under its directory and the root's.</summary>
  private static string[] Libraries(params ProjectFixture[] projects) =>
    projects.SelectMany(project => Directory.GetFiles(project.Path, "*.doo", SearchOption.AllDirectories)).ToArray();

  private static string Manifest(string doo) {
    using var archive = System.IO.Compression.ZipFile.OpenRead(doo);
    using var reader = new StreamReader(archive.GetEntry("manifest.toml")!.Open());
    return reader.ReadToEnd();
  }

  /// <summary>
  /// The inheritance matrix of a project dependency's build: an explicit command-line choice holds, in both
  /// directions; otherwise the dependency's own project file chooses, and otherwise native verification. The root's
  /// project file does not reach the dependency. The dependency is outside the B3 fragment, so a B3 build fails and
  /// a native one succeeds: the route that ran shows, and B3 never falls back to native verification.
  /// </summary>
  [Theory]
  [InlineData(null, null, null)]
  [InlineData(null, "boogie", null)]
  [InlineData(null, "b3", null)]
  [InlineData("boogie", null, null)]
  [InlineData("boogie", "boogie", null)]
  [InlineData("boogie", "b3", null)]
  [InlineData("b3", null, null)]
  [InlineData("b3", "boogie", null)]
  [InlineData("b3", "b3", null)]
  [InlineData(null, null, "b3")]
  [InlineData(null, "b3", "boogie")]
  public async Task ProjectDependencyBuildsWithItsEffectiveBackend(string? cli, string? dependencyBackend, string? rootBackend) {
    using var root = new ProjectFixture();
    using var dependency = new ProjectFixture(OutsideLibrary);
    // A native root names no worker, which it would reject.
    root.WriteProject(rootBackend, worker: rootBackend == "b3");
    dependency.WriteProject(dependencyBackend);
    var library = Path.Combine(dependency.Path, "dfyconfig.toml");
    string[] arguments = ["verify", "dfyconfig.toml", "--library", library];
    var run = await Run([.. arguments, .. Cli(cli)], root.Path);
    var b3 = (cli ?? dependencyBackend) == "b3";
    if (b3) {
      Assert.NotEqual(0, run.ExitCode);
      Assert.Contains(OutsideTheFragmentReason, run.Output);
      Assert.Contains("Failed to build dependency", run.Output);
      Assert.Empty(Libraries(root, dependency));
    } else {
      Assert.Equal(0, run.ExitCode);
      Assert.DoesNotContain("hide/reveal", run.Output);
      Assert.Single(Libraries(root, dependency));
    }
    // Without verification of dependencies, neither backend runs on it.
    var skipped = await Run([.. arguments, "--dont-verify-dependencies", .. Cli(cli)], root.Path);
    Assert.Equal(0, skipped.ExitCode);
    Assert.DoesNotContain("hide/reveal", skipped.Output);
  }

  /// <summary>
  /// A dependency of a dependency: a project file's choice reaches neither the projects it depends on nor the
  /// project that depends on it, and an explicit command-line choice holds at every depth.
  /// </summary>
  [Theory]
  [InlineData(null, "b3", null, true)]
  [InlineData(null, null, "b3", false)]
  [InlineData(null, "boogie", "b3", false)]
  [InlineData("b3", "boogie", null, false)]
  [InlineData("boogie", "b3", "b3", true)]
  public async Task ADependencyOfADependencyHasItsOwnEffectiveBackend(string? cli, string? middleBackend,
    string? leafBackend, bool builds) {
    using var root = new ProjectFixture();
    using var middle = new ProjectFixture("module Mid { function G(): int { 2 } }");
    using var leaf = new ProjectFixture(OutsideLibrary);
    root.WriteProject(null);
    static string Quote(string path) => JsonSerializer.Serialize(path.Replace('\\', '/'));
    middle.WriteProject(middleBackend, $"library = [{Quote(Path.Combine(leaf.Path, "dfyconfig.toml"))}]");
    leaf.WriteProject(leafBackend);
    var run = await Run(["verify", "dfyconfig.toml", "--library", Path.Combine(middle.Path, "dfyconfig.toml"), .. Cli(cli)],
      root.Path);
    Assert.Equal(builds, run.ExitCode == 0);
    Assert.Equal(!builds, run.Output.Contains(OutsideTheFragmentReason));
    Assert.Equal(builds ? 2 : 0, Libraries(root, middle, leaf).Length);
  }

  /// <summary>
  /// Positive and negative controls. A correct dependency that selects B3 is built and the root verifies against
  /// it; its library is the one native verification writes. A false lemma fails the build under B3, as natively,
  /// and no library is written. A worker that fails every obligation stops the correct dependency: B3 decides.
  /// </summary>
  [Fact]
  public async Task AProjectDependencyBuildsWithB3() {
    using var root = new ProjectFixture(UsesLibrary);
    using var dependency = new ProjectFixture(ProvableLibrary);
    root.WriteProject(null);
    var library = Path.Combine(dependency.Path, "dfyconfig.toml");
    string[] arguments = ["verify", "dfyconfig.toml", "--library", library];

    var native = await Run([.. arguments, "--verification-backend", "boogie"], root.Path);
    Assert.Equal(0, native.ExitCode);
    var nativeManifest = Manifest(Assert.Single(Libraries(root, dependency)));
    var b3 = await Run(arguments, root.Path);
    Assert.Equal(0, b3.ExitCode);
    Assert.Equal(native, b3);
    Assert.EndsWith("1 verified, 0 errors", b3.Output.Trim());
    // The manifest records no backend; it is the native one, byte for byte.
    Assert.Equal(nativeManifest, Manifest(Assert.Single(Libraries(root, dependency))));

    var marker = Path.Combine(root.Path, "native-prover");
    dependency.WriteProject("b3", $"b3-worker = {JsonSerializer.Serialize(B3Fixtures.TestDll.Replace('\\', '/'))}");
    foreach (var doo in Libraries(root, dependency)) { File.Delete(doo); }
    var failing = await Run(arguments, root.Path, marker, "Failed");
    Assert.NotEqual(0, failing.ExitCode);
    Assert.Contains("Failed to build dependency", failing.Output);
    Assert.Empty(Libraries(root, dependency));
    Assert.False(File.Exists(marker));
    // An explicit command-line worker overrides the dependency's.
    var overridden = await Run([.. arguments, .. Cli("b3")], root.Path, marker, "Failed");
    Assert.Equal(0, overridden.ExitCode);
    Assert.Single(Libraries(root, dependency));
    foreach (var doo in Libraries(root, dependency)) { File.Delete(doo); }

    dependency.WriteProject("b3");
    File.WriteAllText(Path.Combine(dependency.Path, "input.dfy"), ProvableLibrary.Replace("ensures F() == 1", "ensures F() == 2"));
    var nativeFalse = await Run([.. arguments, "--verification-backend", "boogie"], root.Path);
    Assert.Empty(Libraries(root, dependency));
    var b3False = await Run(arguments, root.Path);
    Assert.NotEqual(0, b3False.ExitCode);
    Assert.Equal(nativeFalse, b3False);
    Assert.Contains("a postcondition could not be proved", b3False.Output);
    Assert.Contains("Failed to build dependency", b3False.Output);
    Assert.Empty(Libraries(root, dependency));
  }

  /// <summary>
  /// The logs of a B3 invocation cover its whole run (issue 126): a project dependency's build writes none of its own,
  /// which would collide with the invocation's. Both backends contribute implementation rows to each run log.
  /// </summary>
  [Theory]
  [InlineData("b3", "verify")]
  [InlineData(null, "verify")]
  [InlineData("b3", "build")]
  [InlineData("boogie", "build")]
  public async Task ADependencyBuildJoinsTheInvocationsLogs(string? dependencyBackend, string command) {
    using var root = new ProjectFixture(UsesLibrary);
    using var dependency = new ProjectFixture(ProvableLibrary);
    dependency.WriteProject(dependencyBackend, worker: dependencyBackend == "b3");
    var library = Path.Combine(dependency.Path, "dfyconfig.toml");
    var run = await Run([command, "dfyconfig.toml", "--library", library,
      "--log-format", "json;LogFileName=run.json", "--log-format", "csv",
      "--log-format", "text;LogFileName=run.txt", "--log-format", "trx"], root.Path);
    Assert.Equal(0, run.ExitCode);
    var rows = ReadLog(root.Path, "run.json");
    Assert.Equal(2, rows.Length);
    var directory = Path.Combine(root.Path, "TestResults");
    var csv = File.ReadAllLines(Assert.Single(Directory.GetFiles(directory, "*.csv")));
    Assert.Equal(3, csv.Length);
    var trx = XDocument.Load(Assert.Single(Directory.GetFiles(directory, "*.trx")));
    var trxRows = trx.Descendants().Where(element => element.Name.LocalName == "UnitTestResult").ToList();
    Assert.Equal(2, trxRows.Count);
    var human = File.ReadAllText(Path.Combine(root.Path, "run.txt"));
    var libraryBackend = dependencyBackend == "b3" ? "b3" : "boogie";
    foreach (var (name, backend, project) in new[] {
               ("Root.M (correctness)", "b3", root), ("Lib.L (correctness)", libraryBackend, dependency)
             }) {
      var row = Assert.Single(rows, row => row.GetProperty("name").GetString() == name);
      var outcome = backend == "b3" ? "Verified" : "Correct";
      Assert.Equal(backend, row.GetProperty("backend").GetString());
      Assert.Equal(outcome, row.GetProperty("outcome").GetString());
      Assert.Equal(Path.Combine(project.Path, "input.dfy"), row.GetProperty("source").GetString());
      Assert.True(row.GetProperty("line").GetInt32() > 0);
      var duration = row.GetProperty("runTime").GetString()!;
      Assert.True(TimeSpan.Parse(duration) > TimeSpan.Zero);
      var resourceCount = row.GetProperty("resourceCount");
      Assert.Equal(JsonValueKind.Number, resourceCount.ValueKind);
      Assert.True(resourceCount.GetInt64() > 0);
      Assert.Equal(JsonValueKind.Null, row.GetProperty("randomSeed").ValueKind);
      Assert.Equal(JsonValueKind.Null, row.GetProperty("vcResults").ValueKind);
      var csvRow = Assert.Single(csv, line => line.StartsWith($"\"{name}\","));
      Assert.StartsWith($"\"{name}\",{outcome},{duration},{resourceCount.GetInt64()},unavailable,{backend},", csvRow);
      var trxRow = Assert.Single(trxRows, element => element.Attribute("testName")?.Value == name);
      Assert.Equal("Passed", trxRow.Attribute("outcome")?.Value);
      Assert.Contains($"Backend: {backend}", trxRow.Value);
      Assert.Contains($"ResourceCount: {resourceCount.GetInt64()}", trxRow.Value);
      Assert.Contains("RandomSeed: unavailable", trxRow.Value);
      var definition = Assert.Single(trx.Descendants(),
        element => element.Name.LocalName == "UnitTest" && element.Attribute("name")?.Value == name);
      Assert.Contains(definition.Elements(), element => element.Name.LocalName == "TestMethod" &&
        element.Attribute("adapterTypeName")?.Value == $"executor://dafnyverifier/{backend}");
      Assert.Contains($"{name} [{backend}, ", human);
    }
  }

  [Theory]
  [InlineData(true)]
  [InlineData(false)]
  public async Task NestedNativeDependenciesJoinOnlyB3Invocations(bool b3Invocation) {
    using var root = new ProjectFixture(UsesLibrary);
    using var middle = new ProjectFixture(ProvableLibrary);
    using var leaf = new ProjectFixture("module Leaf { lemma L(x: int) ensures x + 1 > x {} }");
    var leafProject = JsonSerializer.Serialize(Path.Combine(leaf.Path, "dfyconfig.toml").Replace('\\', '/'));
    root.WriteProject(b3Invocation ? "b3" : null);
    middle.WriteProject(b3Invocation ? null : "b3", $"library = [{leafProject}]");
    leaf.WriteProject("boogie", worker: false);

    // JSON diagnostics install a printer on the root. Dependency options copy that printer by reference.
    var run = await Run(["verify", "dfyconfig.toml", "--json-diagnostics",
      "--library", Path.Combine(middle.Path, "dfyconfig.toml"), "--log-format", "json;LogFileName=run.json",
      "--log-format", "text"], root.Path);
    Assert.Equal(0, run.ExitCode);
    var rows = ReadLog(root.Path, "run.json").ToDictionary(row => row.GetProperty("name").GetString()!);
    if (b3Invocation) {
      Assert.Equal(3, rows.Count);
      Assert.Equal("boogie", rows["Leaf.L (correctness)"].GetProperty("backend").GetString());
      Assert.Equal("boogie", rows["Lib.L (correctness)"].GetProperty("backend").GetString());
      Assert.Equal("b3", rows["Root.M (correctness)"].GetProperty("backend").GetString());
    } else {
      var rootRow = Assert.Single(rows);
      Assert.Equal("Root.M (correctness)", rootRow.Key);
      Assert.False(rootRow.Value.TryGetProperty("backend", out _));
      Assert.DoesNotContain("Leaf.L (correctness)", run.Output);
      Assert.Contains($"Lib.L (correctness) [{Path.Combine(middle.Path, "input.dfy")}(", run.Output);
    }
  }

  /// <summary>
  /// A dependency built with B3 passes the capability gate of the invoked command, over its effective options, and
  /// B3 still refuses to build a library with a modular termination record. Each refusal names the dependency. The
  /// native-only options come from the command line, the root's project file, and the dependency's library options
  /// (a library-neutral --boogie argument, which library admission accepts).
  /// </summary>
  [Theory]
  [InlineData("", "", "--isolate-assertions", "cannot be combined with --isolate-assertions")]
  [InlineData("", "isolate-assertions = true", null, "cannot be combined with --isolate-assertions")]
  [InlineData("boogie = [\"/normalizeDeclarationOrder:1\"]", "", null, "cannot be combined with --boogie")]
  [InlineData("b3-worker = \"absent-worker.dll\"", "", null, "requires --b3-worker")]
  [InlineData("nonsense = true", "", null, "unknown project options: nonsense")]
  [InlineData("cache-verification = 2", "", null, "only native verification supports: cache-verification")]
  [InlineData("", "", "--bprint", "cannot be combined with --bprint")]
  [InlineData("", "", "--modular-termination", "cannot build a library with a modular termination record")]
  public async Task AProjectDependencyIsGatedForB3(string dependencyExtra, string rootExtra, string? cliOption,
    string diagnostic) {
    using var root = new ProjectFixture();
    using var dependency = new ProjectFixture(ProvableLibrary);
    root.WriteProject(null, rootExtra);
    dependency.WriteProject("b3", dependencyExtra);
    var library = Path.Combine(dependency.Path, "dfyconfig.toml");
    string[] option = cliOption switch {
      null => [],
      "--bprint" => [cliOption, Path.Combine(root.Path, "probe.bpl")],
      _ => [cliOption]
    };
    var run = await Run(["verify", "dfyconfig.toml", "--library", library, .. option], root.Path);
    Assert.NotEqual(0, run.ExitCode);
    Assert.Contains(diagnostic, run.Output);
    if (cliOption != "--modular-termination") {
      Assert.Contains("Cannot build dependency", run.Output);
    } else {
      Assert.Contains("Failed to build dependency", run.Output);
    }
    Assert.Empty(Libraries(root, dependency));
    // The same project builds natively.
    var native = await Run(["verify", "dfyconfig.toml", "--library", library, .. option, "--verification-backend", "boogie"],
      root.Path);
    Assert.DoesNotContain("Cannot build dependency", native.Output);
  }

  /// <summary>
  /// The legacy CLI has no B3 selection and no command whose gate a dependency's build could share, so it still
  /// refuses a dependency that selects B3. A native dependency is verified natively (the legacy CLI then cannot
  /// write its library, as before).
  /// </summary>
  [Theory]
  [InlineData("b3", false)]
  [InlineData("boogie", true)]
  public async Task TheLegacyCliRefusesAB3Dependency(string dependencyBackend, bool native) {
    using var root = new ProjectFixture();
    using var dependency = new ProjectFixture(ProvableLibrary);
    dependency.WriteProject(dependencyBackend, worker: dependencyBackend == "b3");
    var run = await Run(["/compile:0", "/useBaseNameForFileName", $"/proverOpt:PROVER_PATH={B3Fixtures.Z3}",
      $"/library:{Path.Combine(dependency.Path, "dfyconfig.toml")}", "input.dfy"], root.Path);
    Assert.NotEqual(0, run.ExitCode);
    Assert.Equal(!native, run.Output.Contains("Building a project dependency with --verification-backend b3 is unsupported"));
    Assert.Equal(native, run.Output.Contains("1 verified, 0 errors"));
    Assert.Empty(Libraries(root, dependency));
  }

  [Theory]
  [InlineData("--verification-time-limit", "0", "between 1 and 600 seconds")]
  [InlineData("--verification-time-limit", "601", "between 1 and 600 seconds")]
  [InlineData("--cores", "2147483648", "signed 32-bit integer")]
  public async Task UnsupportedLimitsFailBeforeVerification(string option, string value, string diagnostic) {
    var run = await Run(["verify", "input.dfy", "--verification-backend", "b3", option, value], null);
    Assert.Equal(1, run.ExitCode);
    Assert.Contains(diagnostic, run.Output);
  }

  [Theory]
  [InlineData("--disable-nonlinear-arithmetic")]
  [InlineData("--arithmetic-solver:6")]
  [InlineData("--verification-time-limit:30")]
  [InlineData("--resource-limit:1000000")]
  [InlineData("--cores:1")]
  [InlineData("--progress:Symbol")]
  public async Task MappedOptionsRetainPositiveAndNegativeProofs(string option) {
    foreach (var source in new[] { "method Good(x: int) requires x > 1 { assert x > 0; }", FalsePostcondition }) {
      var native = await Verify(source, null, [option]);
      var b3 = await Verify(source, "b3", [option]);
      Assert.Equal(source == FalsePostcondition ? 4 : 0, native.ExitCode);
      Assert.Equal(native, b3);
    }
  }

  [Theory]
  [InlineData("", "4")]
  [InlineData("{:z3ArithmeticSolver 6}", "6")]
  public async Task WorkerLimitsAndArgumentsAreApplied(string moduleOptions, string solverMode) {
    using var files = new ProjectFixture($$"""
      module {{moduleOptions}} A {
        method M(x: int) requires x > 1 { assert x > 0; }
      }
      """);
    var probe = Path.Combine(files.Path, "worker-probe");
    var proverMarker = Path.Combine(files.Path, "native-prover");
    var versionPeer = Path.Combine(AppContext.BaseDirectory, OperatingSystem.IsWindows() ? "DafnyB3.Test.exe" : "DafnyB3.Test");
    var run = await Run(["verify", "input.dfy", "--verification-backend", "b3", "--standard-libraries:false",
      "--verification-time-limit", "2", "--resource-limit", "89", "--cores", "1",
      "--arithmetic-solver", "4", "--disable-nonlinear-arithmetic",
      "--solver-path", Path.Combine(files.Path, "unused-solver"),
      "--b3-worker", B3Fixtures.TestDll, "--b3-solver", versionPeer], files.Path, proverMarker, probe);
    Assert.Equal(4, run.ExitCode);
    Assert.Contains("ToolError: the worker failed: Worker did not complete the manifest", run.Output);
    Assert.False(File.Exists(proverMarker));
    var arguments = File.ReadAllLines(probe);
    Assert.Contains($"smt.arith.solver={solverMode}", arguments);
    Assert.Contains("smt.arith.nl=false", arguments);
    Assert.Contains("smt.refine_inj_axioms=false", arguments);
    Assert.Contains("89", arguments);
    Assert.Contains("2", arguments);
    Assert.Contains("report-progress=True", arguments);
  }

  /// <summary>
  /// The run asks for 20 seconds and 89 resource units. A declaration's own limit reaches the worker in its place, larger
  /// or smaller, in the units of the native backend (issue 906).
  /// </summary>
  [Theory]
  [InlineData("", "20", "89")]
  [InlineData("{:timeLimit 7}", "7", "89")]
  [InlineData("{:timeLimit 21}", "21", "89")]
  [InlineData("{:rlimit 3}", "20", "3000")]
  [InlineData("{:resource_limit 3}", "20", "3")]
  [InlineData("{:resource_limit \"2e3\"}", "20", "2000")]
  [InlineData("{:resource_limit 0}", "20", null)]
  [InlineData("{:timeLimitMultiplier 2}", "20", "178")]
  [InlineData("{:timeLimit 7} {:rlimit 3}", "7", "3000")]
  [InlineData("@TimeLimit(7)", "7", "89")]
  [InlineData("@ResourceLimit(\"3\")", "20", "3")]
  public async Task ADeclarationsLimitsReachTheWorker(string attribute, string seconds, string? resources) {
    var declaration = attribute.StartsWith('@') ? $"{attribute} method M" : $"method {attribute} M";
    using var files = new ProjectFixture($"{declaration}(x: int) requires x > 1 {{ assert x > 0; }}");
    var probe = Path.Combine(files.Path, "worker-probe");
    await Run(["verify", "dfyconfig.toml", "--b3-worker", B3Fixtures.TestDll, "--verification-time-limit", "20",
      "--resource-limit", "89"], files.Path, workerProbe: probe);
    var arguments = File.ReadAllLines(probe);
    Assert.Equal(seconds, Assert.Single(Following("--goal-deadline-seconds")));
    Assert.Equal(resources, Following("--rlimit").SingleOrDefault());

    IEnumerable<string> Following(string name) => arguments.Zip(arguments.Skip(1))
      .Where(pair => pair.First == name).Select(pair => pair.Second);
  }

  /// <summary>
  /// The attribute wins over the option in both directions, and only for its own declaration, on both backends:
  /// 100 units are never enough for this proof, and 100 million are.
  /// </summary>
  [Theory]
  [InlineData("{:resource_limit 100}", "100000000", "M")]
  [InlineData("{:resource_limit 100000000}", "100", "N")]
  [InlineData("{:rlimit 100000}", "100", "N")]
  public async Task ADeclarationsResourceLimitWinsOverTheOptionAsNatively(string attribute, string option, string exhausted) {
    var source = $$"""
      method {{attribute}} M(x: int) requires x > 1 { assert x > 0; }
      method N(x: int) requires x > 1 { assert x > 0; }
      """;
    foreach (var backend in new[] { null, "b3" }) {
      var run = await Verify(source, backend, ["--resource-limit", option]);
      Assert.Equal(4, run.ExitCode);
      Assert.Contains("1 verified, 0 errors, 1 out of resource", run.Output);
      Assert.Contains($"input.dfy({(exhausted == "M" ? 1 : 2)},", run.Output);
      Assert.DoesNotContain($"input.dfy({(exhausted == "M" ? 2 : 1)},", run.Output);
    }
  }

  /// <summary>B3 always runs with a time limit, so it refuses what it cannot apply, and only for that declaration.</summary>
  [Theory]
  [InlineData("{:timeLimit 0}", 0)]
  [InlineData("{:timeLimit 601}", 601)]
  [InlineData("{:timeLimitMultiplier 21}", 630)]
  public async Task ATimeLimitOutsideTheRangeOfB3IsUnsupported(string attribute, int seconds) {
    var source = $$"""
      method {{attribute}} M(x: int) requires x > 1 { assert x > 0; }
      method {:timeLimit 600} N(x: int) requires x > 1 { assert x > 0; }
      """;
    var native = await Verify(source, null);
    Assert.Equal(0, native.ExitCode);
    var run = await Verify(source, "b3", ["--verification-time-limit", "30"]);
    Assert.Equal(4, run.ExitCode);
    Assert.Contains($"{{:timeLimit}} or {{:timeLimitMultiplier}} gives a time limit of {seconds} seconds", run.Output);
    Assert.Contains("requires one between 1 and 600 seconds", run.Output);
    Assert.Contains("1 verified", run.Output);
  }

  /// <summary>
  /// One warning for each declaration with attributes that split or select checks, wherever they are in it, and none for
  /// another declaration, for one that is not verified, for the native backend, or without verification.
  /// </summary>
  [Fact]
  public async Task SplittingAttributesAreReportedOncePerDeclaration() {
    const string source = """
      method {:isolate_assertions} {:vcs_max_splits 4} M(x: int) requires x > 1 {
        assert {:split_here} x > 0;
        if x > 5 { assert {:split_here} x > 4 by { assert {:focus} x > 3; } }
      }
      @IsolateAssertions
      lemma L() {}
      function F(x: int): (r: int) requires x > 1 ensures {:split_here} r > 1 { x }
      function G(x: int): int { x } by method { assert {:split_here} x == x; return x; }
      class C {
        method {:selective_checking} N() { assert {:start_checking_here} true; }
      }
      method {:vcs_max_splits} Plain(s: seq<int>) requires forall i {:split} :: 0 <= i < |s| ==> s[i] > 0 && s[i] < 9 { assert |s| >= 0; }
      least predicate P(x: int) { x == 0 || P(x - 1) }
      least lemma {:isolate_assertions} Least(x: int) requires P(x) {}
      method {:verify false} {:isolate_assertions} Skipped() { assert {:split_here} true; }
      module {:verify false} Off { method {:isolate_assertions} Skipped() {} }
      """;
    string[] expected = [
      "input.dfy(1,49): Warning: the B3 backend checks each assertion separately, so on method 'M' it does not split or select checks by {:focus}, {:isolate_assertions}, {:split_here}, {:vcs_max_splits}",
      "input.dfy(6,6): Warning: the B3 backend checks each assertion separately, so on lemma 'L' it does not split or select checks by {:isolate_assertions}",
      "input.dfy(7,9): Warning: the B3 backend checks each assertion separately, so on function 'F' it does not split or select checks by {:split_here}",
      "input.dfy(8,9): Warning: the B3 backend checks each assertion separately, so on function 'G' it does not split or select checks by {:split_here}",
      "input.dfy(14,34): Warning: the B3 backend checks each assertion separately, so on least lemma 'Least' it does not split or select checks by {:isolate_assertions}",
      "input.dfy(10,31): Warning: the B3 backend checks each assertion separately, so on method 'C.N' it does not split or select checks by {:selective_checking}, {:start_checking_here}"
    ];
    var b3 = await Verify(source, "b3");
    Assert.Equal(expected, Warnings(b3.Output));
    // As for any other warning, --allow-warnings decides the exit code.
    Assert.Equal(2, b3.ExitCode);
    var allowed = await Verify(source, "b3", ["--allow-warnings"]);
    Assert.Equal(0, allowed.ExitCode);
    Assert.Equal(expected, Warnings(allowed.Output));
    Assert.Empty(Warnings((await Verify(source, null)).Output));

    using var files = new ProjectFixture(source);
    var build = await Run(["build", "dfyconfig.toml", "--no-verify"], files.Path);
    Assert.Empty(Warnings(build.Output));

    static IEnumerable<string> Warnings(string output) => output.Split('\n').Where(line => line.Contains("Warning: the B3 backend"));
  }

  [Theory]
  [InlineData("1", false)]
  [InlineData("2", true)]
  [InlineData("1", false, "build")]
  [InlineData("2", true, "build")]
  public async Task WorkerCapacityIsSharedAcrossModules(string cores, bool overlap, string command = "verify") {
    using var files = new ProjectFixture("""
      module First {
        method A(x: int) requires x > 1 { assert x > 0; }
      }
      module Second {
        method B(x: int) requires x > 1 { assert x > 0; }
      }
      """);
    var probe = Directory.CreateDirectory(Path.Combine(files.Path, "workers")).FullName;
    var proverMarker = Path.Combine(files.Path, "native-prover");
    var versionPeer = Path.Combine(AppContext.BaseDirectory, OperatingSystem.IsWindows() ? "DafnyB3.Test.exe" : "DafnyB3.Test");
    string[] window = command == "verify" ? ["--verification-module-window", "2"] : [];
    var run = await Run([command, "input.dfy", "--verification-backend", "b3", "--standard-libraries:false",
      .. window, "--cores", cores,
      "--b3-worker", B3Fixtures.TestDll, "--b3-solver", versionPeer], files.Path, proverMarker, probe);
    Assert.Equal(4, run.ExitCode);
    Assert.False(File.Exists(proverMarker));
    Assert.Equal(2, Directory.GetFiles(probe, "*.done").Length);
    Assert.Equal(overlap, Directory.GetFiles(probe, "*.overlap").Length != 0);
  }

  [Fact]
  public async Task LogsMatchNativeUnitsAcrossModules() {
    using var files = new ProjectFixture("""
      module First {
        method M(x: int) requires x > 1 { assert x > 0; assert x >= 1; }
      }
      module Second {
        method M() { assert false; }
      }
      """);
    var native = await Run(["verify", "dfyconfig.toml", "--verification-backend", "boogie",
      "--log-format", "json;LogFileName=native.json"], files.Path);
    var b3 = await Run(["verify", "dfyconfig.toml", "--cores", "2", "--verification-module-window", "2",
      "--log-format", "json;LogFileName=b3.json", "--log-format", "csv", "--log-format", "trx",
      "--log-format", "text;LogFileName=b3.txt"], files.Path);
    Assert.Equal(4, native.ExitCode);
    Assert.Equal(4, b3.ExitCode);
    Assert.Contains("1 verified, 1 error", b3.Output);
    var expected = ReadLog(files.Path, "native.json");
    var actual = ReadLog(files.Path, "b3.json");
    Assert.Equal(2, expected.Length);
    Assert.Equal(expected.Select(row => row.GetProperty("name").GetString()).Order(),
      actual.Select(row => row.GetProperty("name").GetString()).Order());
    foreach (var row in actual) {
      var name = row.GetProperty("name").GetString()!;
      var nativeRow = Assert.Single(expected, candidate => candidate.GetProperty("name").GetString() == name);
      var provedNatively = nativeRow.GetProperty("outcome").GetString() == "Correct";
      Assert.Equal(provedNatively, row.GetProperty("outcome").GetString() == "Verified");
      // With MBQI off, this negative control returns unknown. Both verifiers reject it.
      Assert.Equal(provedNatively ? "Verified" : "Inconclusive", row.GetProperty("outcome").GetString());
      Assert.Equal("b3", row.GetProperty("backend").GetString());
      Assert.Equal(Path.Combine(files.Path, "input.dfy"), row.GetProperty("source").GetString());
      Assert.Equal(name.Contains("First") ? 2 : 5, row.GetProperty("line").GetInt32());
      Assert.True(TimeSpan.Parse(row.GetProperty("runTime").GetString()!) > TimeSpan.Zero);
      Assert.True(row.GetProperty("resourceCount").GetInt64() > 0);
      Assert.True(nativeRow.GetProperty("resourceCount").GetInt64() > 0);
      Assert.Equal(JsonValueKind.Null, row.GetProperty("randomSeed").ValueKind);
      Assert.Equal(JsonValueKind.Null, row.GetProperty("vcResults").ValueKind);
    }

    var directory = Path.Combine(files.Path, "TestResults");
    var csv = File.ReadAllLines(Assert.Single(Directory.GetFiles(directory, "*.csv")));
    Assert.Equal(3, csv.Length);
    var trx = XDocument.Load(Assert.Single(Directory.GetFiles(directory, "*.trx")));
    var trxRows = trx.Descendants().Where(el => el.Name.LocalName == "UnitTestResult").ToList();
    Assert.Equal(2, trxRows.Count);
    var human = File.ReadAllText(Path.Combine(files.Path, "b3.txt"));
    foreach (var row in actual) {
      var name = row.GetProperty("name").GetString()!;
      var status = row.GetProperty("outcome").GetString()!;
      var duration = row.GetProperty("runTime").GetString();
      var resources = row.GetProperty("resourceCount").GetInt64();
      Assert.Contains(csv, line => line.StartsWith($"\"{name}\",{status},{duration},{resources},unavailable,b3,",
        StringComparison.Ordinal));
      var test = Assert.Single(trxRows, el => (string?)el.Attribute("testName") == name);
      Assert.Equal(status == "Verified" ? "Passed" : "Failed", (string?)test.Attribute("outcome"));
      Assert.Equal(duration, (string?)test.Attribute("duration"));
      Assert.Equal(TimeSpan.Parse(duration!), (DateTimeOffset)test.Attribute("endTime")! -
        (DateTimeOffset)test.Attribute("startTime")!);
      Assert.Contains($"Outcome: {status}", test.Value);
      Assert.Contains($"ResourceCount: {resources}", test.Value);
      Assert.Contains("RandomSeed: unavailable", test.Value);
      Assert.Contains("AssertionBatch: unavailable", test.Value);
      Assert.Contains(name, human);
    }
  }

  [Fact]
  public async Task LogsUnsupportedAndUnavailableMetrics() {
    using var files = new ProjectFixture("""
      method Hide(n: nat) decreases * {
        var k := n;
        while true decreases * {
          assert n >= 0;
          if k == 7 { while k > 0 decreases * { k := k - 1; } }
        }
      }
      """);
    files.WriteProject("b3", """log-format = ["json;LogFileName=status.json", "csv;LogFileName=status.csv", "trx;LogFileName=status.trx"]""");
    var result = await Run(["verify", "dfyconfig.toml"], files.Path);
    Assert.Equal(4, result.ExitCode);
    Assert.Contains("does not support Hide", result.Output);
    var row = Assert.Single(ReadLog(files.Path, "status.json"));
    Assert.Equal("Unsupported", row.GetProperty("outcome").GetString());
    Assert.Equal(JsonValueKind.Null, row.GetProperty("resourceCount").ValueKind);
    Assert.Contains(",Unsupported,", File.ReadAllText(Path.Combine(files.Path, "status.csv")));
    Assert.Contains(",unavailable,unavailable,b3,", File.ReadAllText(Path.Combine(files.Path, "status.csv")));
    var trx = XDocument.Load(Path.Combine(files.Path, "status.trx"));
    var test = Assert.Single(trx.Descendants().Where(el => el.Name.LocalName == "UnitTestResult"));
    Assert.Equal("Failed", (string?)test.Attribute("outcome"));
    Assert.Contains("Outcome: Unsupported", test.Value);
    Assert.Contains("ResourceCount: unavailable", test.Value);
  }

  [Theory]
  [InlineData("Unknown", "Inconclusive", "0 verified, 2 errors", null)]
  [InlineData("Failed", "Failed", "0 verified, 2 errors", null)]
  [InlineData("Timeout", "Timeout", "time out", null)]
  [InlineData("ToolError", "ToolError", "solver exceptions", null)]
  [InlineData("ResourceLimit", "ResourceExhaustion", "out of resource", null)]
  [InlineData("Proved", "Verified", "1 verified", 3000000022L)]
  [InlineData("ProvedWithoutMetrics", "Verified", "1 verified", null)]
  [InlineData("Inconsistent", "ToolError", "solver exceptions", null)]
  [InlineData("InvalidMetric", "ToolError", "solver exceptions", null)]
  public async Task LogsWorkerStatusAndCompleteResourceTotals(string reply, string status, string summary, long? resources) {
    using var files = new ProjectFixture("""
      method M(x: int) requires x > 1 { assert x > 0; assert x >= 1; }
      """);
    var run = await Run(["verify", "dfyconfig.toml", "--b3-worker", B3Fixtures.TestDll,
      "--log-format", "json;LogFileName=status.json"], files.Path, workerProbe: reply);
    Assert.Equal(status == "Verified" ? 0 : 4, run.ExitCode);
    Assert.Contains(summary, run.Output);
    var row = Assert.Single(ReadLog(files.Path, "status.json"));
    Assert.Equal(status, row.GetProperty("outcome").GetString());
    var count = row.GetProperty("resourceCount");
    Assert.Equal(resources, count.ValueKind == JsonValueKind.Null ? null : count.GetInt64());
  }

  [Fact]
  public async Task LogsJsonToConsole() {
    using var files = new ProjectFixture();
    var result = await Run(["verify", "dfyconfig.toml", "--log-format", "json"], files.Path);
    Assert.Equal(0, result.ExitCode);
    Assert.Contains("\"verificationResults\": [", result.Output);
    Assert.Contains("\"outcome\": \"Verified\"", result.Output);
  }

  [Fact]
  public async Task LogsNeverOverwriteAnExistingFile() {
    using var files = new ProjectFixture();
    var first = await Run(["verify", "dfyconfig.toml", "--log-format", "csv;LogFileName=status.csv"], files.Path);
    Assert.Equal(0, first.ExitCode);
    var path = Path.Combine(files.Path, "status.csv");
    var contents = File.ReadAllText(path);
    var second = await Run(["verify", "dfyconfig.toml", "--log-format", "json;LogFileName=status.csv"], files.Path);
    Assert.Equal(1, second.ExitCode);
    Assert.Contains("'status.csv' already exists", second.Output);
    Assert.DoesNotContain("verified,", second.Output);
    Assert.Equal(contents, File.ReadAllText(path));
  }

  /// <summary>A log that cannot be written is refused before verification, from the command line and from the project.</summary>
  [Theory]
  [InlineData("xml", "unsupported B3 verification logger config: xml")]
  [InlineData("csv;Nope=1", "unsupported B3 verification logger config: csv;Nope=1")]
  [InlineData("csv;LogFileName", "unknown parameter")]
  [InlineData("csv;LogFileName=", "LogFileName must be nonempty")]
  [InlineData("trx;LogFileName=absent/status.trx", "directory of the B3 verification log 'absent/status.trx' does not exist")]
  [InlineData("json;LogFileName=.", "'.' already exists")]
  [InlineData("csv;LogFileName=status.log|text;LogFileName=status.log", "two B3 verification logs have the same file 'status.log'")]
  public async Task AnInvalidLogConfigurationIsRefusedBeforeVerification(string formats, string diagnostic) {
    using var files = new ProjectFixture(Runnable);
    var logs = formats.Split('|');
    foreach (var command in new[] { "verify", "build" }) {
      files.WriteProject("b3");
      var direct = await Run([command, "dfyconfig.toml", .. logs.SelectMany(log => new[] { "--log-format", log })], files.Path);
      Assert.Equal(1, direct.ExitCode);
      Assert.Contains(diagnostic, direct.Output);
      Assert.DoesNotContain("verified,", direct.Output);
      files.WriteProject("b3", $"log-format = [{string.Join(", ", logs.Select(log => $"\"{log}\""))}]");
      Assert.Equal(direct, await Run([command, "dfyconfig.toml"], files.Path));
    }
    Assert.False(File.Exists(Path.Combine(files.Path, "status.log")));
    // Control: a run without the log verifies.
    files.WriteProject("b3");
    Assert.Equal(0, (await Run(["verify", "dfyconfig.toml"], files.Path)).ExitCode);
  }

  private static JsonElement[] ReadLog(string directory, string name) {
    using var doc = JsonDocument.Parse(File.ReadAllText(Path.Combine(directory, name)));
    return doc.RootElement.GetProperty("verificationResults").EnumerateArray().Select(row => row.Clone()).ToArray();
  }

  private sealed class ProjectFixture : IDisposable {
    private readonly DirectoryInfo directory = Directory.CreateTempSubdirectory("b3-project-");
    public string Path => directory.FullName;

    public ProjectFixture(string source = "method Present(x: int) requires x > 1 { assert x > 0; }") {
      File.WriteAllText(System.IO.Path.Combine(Path, "input.dfy"), source);
      WriteProject("b3");
    }

    public void WriteProject(string? backend, string extra = "", bool worker = true) {
      static string Quote(string path) => System.Text.Json.JsonSerializer.Serialize(path.Replace('\\', '/'));
      var solver = Environment.GetEnvironmentVariable("Z3") ?? B3Fixtures.Z3;
      File.WriteAllText(System.IO.Path.Combine(Path, "dfyconfig.toml"),
        $"""
        includes = ["input.dfy"]
        [options]
        {(backend == null ? "" : $"verification-backend = \"{backend}\"")}
        {(backend == null || !worker || extra.Contains("b3-worker") ? "" : $"b3-worker = {Quote(B3Fixtures.WorkerDll)}")}
        solver-path = {Quote(solver)}
        use-basename-for-filename = true
        standard-libraries = false
        show-snippets = false
        cores = 1
        {extra}
        """);
    }

    public void Dispose() => directory.Delete(true);
  }

  private static async Task<(int ExitCode, string Output)> Verify(string source, string? backend,
    IEnumerable<string>? extra = null, string? proverMarker = null) {
    var directory = Directory.CreateTempSubdirectory("b3-backend-");
    try {
      File.WriteAllText(Path.Combine(directory.FullName, "input.dfy"), source.ReplaceLineEndings("\n") + "\n");
      var arguments = new List<string> { "verify", "input.dfy", "--use-basename-for-filename", "--cores", "2" };
      extra = extra?.ToList() ?? [];
      if (!extra.Any(argument => argument == "--cores" || argument.StartsWith("--cores:", StringComparison.Ordinal))) {
        arguments.AddRange(["--cores", "2"]);
      }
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
    string? proverMarker = null, string? workerProbe = null) {
    var info = new ProcessStartInfo(B3Fixtures.Dotnet) {
      RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false,
      WorkingDirectory = directory ?? Path.GetTempPath()
    }.WithArguments([Driver, .. arguments]);
    if (proverMarker != null) { info.Environment[ProverMarkerVariable] = proverMarker; }
    if (workerProbe != null) { info.Environment[WorkerProbeVariable] = workerProbe; }
    using var process = Process.Start(info)!;
    var output = process.StandardOutput.ReadToEndAsync();
    var error = process.StandardError.ReadToEndAsync();
    using var deadline = new CancellationTokenSource(TimeSpan.FromMinutes(10));
    await process.WaitForExitAsync(deadline.Token);
    return (process.ExitCode, Regex.Replace(await output + await error, @"\r\n", "\n"));
  }

  private static string Driver => Path.Combine(B3Fixtures.RepositoryRoot, "Binaries", "net10.0", "DafnyDriver.dll");
}
