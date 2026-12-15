using System.Diagnostics;
using DafnyB3;
using DafnyB3.Backend;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyDriver.Test;

/// <summary>
/// Controls for the B3 lowering on hand-written Boogie, for what Dafny's translation never emits but the
/// lowering must still get right: each program goes through the lowering, the B3 worker and the pinned
/// Z3, and is compared with what native Boogie concludes with the same Z3.
/// </summary>
public class B3LoweringTests {
  /// <summary>
  /// A call constrains its outputs by the callee's formals, as Boogie does, never by the where clause of
  /// the caller's target. Boogie fails the assertion: P promises nothing about r. A lowering that kept x
  /// (no havoc) would prove it too, from the where clause assumed on entry.
  /// </summary>
  [Fact]
  public async Task ACallOutputIsConstrainedByTheCalleeNotByTheCallersWhereClause() {
    const string caller = "procedure Q(); implementation Q() { var x: int where x >= 0; call x := P(); assert x >= 0; }";
    await Agree("procedure P() returns (r: int);\n" + caller, VerificationOutcome.Failed);
    // The callee's own where clause is assumed.
    await Agree("procedure P() returns (r: int where r >= 0);\n" + caller, VerificationOutcome.Verified);
  }

  /// <summary>An axiom the fragment cannot lower is dropped whole, never weakened to a part of it.</summary>
  [Fact]
  public async Task AnAxiomWithAnUnlowerableAntecedentIsDroppedWhole() {
    const string program = "function F(x: int): int;\nconst M: [int]int;\naxiom {0} ==> F(1) == 1;\n" +
                           "procedure Q(); implementation Q() { assert F(1) == 1; }";
    // Natively the axiom is used, so only the lowering is compared here.
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program.Replace("{0}", "M[0] == 0"))).Outcome);
    // Control: the same axiom with a lowerable antecedent is used.
    await Agree(program.Replace("{0}", "0 == 0"), VerificationOutcome.Verified);
  }

  /// <summary>{:identity} is trusted only where the program defines the function as the identity.</summary>
  [Fact]
  public async Task TheIdentityAttributeAloneIsNotTrusted() {
    const string check = "\nprocedure Q(); implementation Q() { assert G(1) == 1; }";
    await Agree("function {:identity} G(x: int): int;" + check, VerificationOutcome.Failed);
    await Agree("function {:identity} G(x: int): int;\naxiom (forall x: int :: G(x) >= x);" + check, VerificationOutcome.Failed);
    await Agree("function {:identity} G(x: int): int;\naxiom (forall x: int :: G(x) == x);" + check, VerificationOutcome.Verified);
    await Agree("function {:identity} G(x: int): int { x }" + check, VerificationOutcome.Verified);
  }

  // M1 (https://github.com/erniecohen/dafny/issues/121): canonical names and nominal sorts.

  /// <summary>
  /// Distinct Boogie names stay distinct: each of these four would collide with another under a mangling
  /// that replaced every other character by one character, or that kept <c>$</c>, the escape character.
  /// </summary>
  [Fact]
  public async Task CanonicalNamesAreInjective() {
    const string program = "const a#b: int; const a_b: int; const a.b: int; const a$0023b: int;\n" +
                           "axiom a#b == 1; axiom a_b == 2; axiom a.b == 3; axiom a$0023b == 4;\n" +
                           "procedure Q(); implementation Q() { assert {0}; }";
    await Agree(program.Replace("{0}", "a#b == 1 && a_b == 2 && a.b == 3 && a$0023b == 4"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "a#b == 2"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "a$0023b == 1"), VerificationOutcome.Failed);
  }

  /// <summary>A type, a constant, a function and a local may share a Boogie name: they are distinct symbols.</summary>
  [Fact]
  public async Task NamesOfDifferentKindsDoNotCollide() {
    const string program = "type k; const k: k; function F(x: k): int; axiom F(k) == 7;\n" +
                           "const n: int; axiom n == 1; function n(x: int): int; axiom (forall x: int :: {n(x)} n(x) == x + 1);\n" +
                           "procedure Q(); implementation Q() { var v: k; var F: int; v := k; F := n(n); assert {0}; }";
    await Agree(program.Replace("{0}", "F(v) == 7 && F == 2"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "F(v) == 8"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "F == 1"), VerificationOutcome.Failed);
  }

  /// <summary>A zero-arity type is a sort of its own: equal arguments give equal results, and nothing more.</summary>
  [Fact]
  public async Task CongruenceHoldsOverANominalSort() {
    const string program = "type ref; function F(r: ref): int;\n" +
                           "procedure Q(a: ref, b: ref); {0}\nimplementation Q(a: ref, b: ref) { assert F(a) == F(b); }";
    await Agree(program.Replace("{0}", "requires a == b;"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", ""), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Each zero-arity type is a sort of its own, never merged with int or with another type. Merging is not
  /// refutable by matching alone: a type-correct program never puts a term of one sort where another is
  /// expected, and the solver runs without model-based instantiation. So the sorts are checked in the
  /// lowered text, and the axiom that would expose a merge, a single-element type, is checked semantically.
  /// </summary>
  [Fact]
  public async Task NominalSortsAreNotMerged() {
    const string program = "type char; type A; type B; const a: A; function k(x: A): bool;\n" +
                           "axiom (forall x: A :: {k(x)} x == a);\n" +
                           "procedure Q(); implementation Q() { var c: char; var n: int; var u, v: A; var p, q: B;\n" +
                           "  assume k(u) && k(v); assert {0}; }";
    var lowered = Lowered(program.Replace("{0}", "u == v"));
    Assert.Contains("type T.char\n", lowered);
    Assert.Contains("type T.A\n", lowered);
    Assert.Contains("type T.B\n", lowered);
    Assert.Contains("var V.c: T.char\n", lowered);
    Assert.Contains("var V.n: int\n", lowered);
    Assert.Contains("var V.u: T.A\n", lowered);
    Assert.Contains("var V.p: T.B\n", lowered);
    await Agree(program.Replace("{0}", "u == v"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "p == q"), VerificationOutcome.Failed);
  }

  /// <summary>A type synonym is its expansion, so a value of the synonym meets the axioms of the type.</summary>
  [Fact]
  public async Task TypeSynonymsAreExpanded() {
    const string program = "type T; type S = T; function F(x: T): int; axiom (forall x: T :: F(x) == 1);\n" +
                           "procedure Q(s: S); implementation Q(s: S) { assert F(s) == {0}; }";
    await Agree(program.Replace("{0}", "1"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "2"), VerificationOutcome.Failed);
  }

  /// <summary>
  /// A type constructor with arguments is not modeled, so a check over it is unsupported. Were the arguments
  /// ignored, <c>C int</c> and <c>C bool</c> would be one sort, and this check, which Boogie does not prove,
  /// would follow from the axiom about <c>C int</c>.
  /// </summary>
  [Fact]
  public async Task ATypeConstructorWithArgumentsIsNotModeled() {
    const string program = "type C _; const c0: C int; axiom (forall x: C int :: x == c0);\n" +
                           "procedure Q(u: C bool, v: C bool);\n" +
                           "implementation Q(u: C bool, v: C bool) { var w: C int; w := c0; assert u == v; }";
    Assert.Equal(VerificationOutcome.Failed, await Native(program));
    Assert.Equal(VerificationOutcome.Unsupported, (await Verify(program)).Outcome);
  }

  /// <summary>
  /// A type with a builtin interpretation is not modeled as an uninterpreted sort, which would lose the
  /// interpretation. (The pinned native Boogie stops on this program, so there is no native verdict.)
  /// </summary>
  [Fact]
  public async Task ABuiltinTypeIsNotModeled() {
    const string program = "type {:builtin \"Int\"} J; procedure Q(j: J); implementation Q(j: J) { assert j == j; }";
    Assert.Equal(VerificationOutcome.Unsupported, (await Verify(program)).Outcome);
  }

  /// <summary>No global variable is modeled, so <c>old(e)</c> can be lowered as <c>e</c>.</summary>
  [Fact]
  public async Task GlobalVariablesAreNotModeled() {
    const string program = "var g: int; procedure Q(); modifies g;\nimplementation Q() { g := g + 1; assert {0}; }";
    foreach (var check in new[] { "g == old(g) + 1", "g >= 0 ==> g >= 0", "old(g) == old(g)" }) {
      Assert.Equal(VerificationOutcome.Verified, await Native(program.Replace("{0}", check)));
      Assert.Equal(VerificationOutcome.Unsupported, (await Verify(program.Replace("{0}", check))).Outcome);
    }
  }

  /// <summary>A B3 program too large for the worker's frame is not proved, and never truncated.</summary>
  [Fact]
  public async Task AProgramOverTheFrameLimitIsUnsupported() {
    // A chain of 4000 axioms, each relevant through the one before it.
    var count = 4000;
    var program = string.Join("\n", Enumerable.Range(0, count).Select(i => $"const k{i}: int;")) + "\n" +
                  string.Join("\n", Enumerable.Range(0, count - 1).Select(i => $"axiom k{i} == k{i + 1};")) +
                  "\nprocedure Q(); implementation Q() { assert k0 == k" + (count - 1) + "; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    var result = await Verify(program);
    var obligation = Assert.Single(result.Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("over the worker's limit of 65536", obligation.Reason);
  }

  /// <summary>The B3 program of the first obligation of the program's one implementation.</summary>
  private static string Lowered(string text) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var lowering = new B3Lowering(program, Assert.Single(program.Implementations));
    Assert.Null(lowering.Unsupported);
    var (lowered, unsupported) = lowering.Lower(0);
    Assert.Null(unsupported);
    return lowered!.ReplaceLineEndings("\n");
  }

  /// <summary>Asserts that native Boogie and the B3 backend both reach <paramref name="expected"/>.</summary>
  private static async Task Agree(string text, VerificationOutcome expected) {
    Assert.Equal(expected, await Native(text));
    Assert.Equal(expected, (await Verify(text)).Outcome);
  }

  /// <summary>
  /// What native Boogie concludes about the program's one implementation, with its default options and the
  /// pinned Z3.
  /// </summary>
  private static async Task<VerificationOutcome> Native(string text) {
    var options = new Bpl.CommandLineOptions(TextWriter.Null, new Bpl.ConsolePrinter());
    Assert.True(options.Parse([$"/proverOpt:PROVER_PATH={Z3}"]));
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    using var engine = Bpl.ExecutionEngine.CreateWithoutSharedCache(options);
    Assert.Equal(Bpl.PipelineOutcome.ResolvedAndTypeChecked, engine.ResolveAndTypecheck(program, "input.bpl", out _));
    var statistics = new Bpl.PipelineStatistics();
    Assert.Equal(Bpl.PipelineOutcome.VerificationCompleted,
      await engine.InferAndVerify(TextWriter.Null, program, statistics, "native"));
    return statistics switch {
      { ErrorCount: > 0 } => VerificationOutcome.Failed,
      { VerifiedCount: 1, InconclusiveCount: 0, TimeoutCount: 0, OutOfResourceCount: 0, OutOfMemoryCount: 0,
        SolverExceptionCount: 0 } => VerificationOutcome.Verified,
      _ => VerificationOutcome.Inconclusive
    };
  }

  private static async Task<B3VerificationResult> Verify(string text) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var configuration = new B3Configuration(new WorkerCommand(Dotnet,
      [Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll"), "--protocol-v2", "--solver", Z3,
        "--goal-deadline-seconds", "60"]), 60, null);
    var implementation = Assert.Single(B3VerificationBackend.SelectedImplementations(options, program));
    var result = await new B3VerificationWork(options, configuration, program, implementation)
      .RunAsync(CancellationToken.None);
    Assert.Null(result.Unsupported);
    return result;
  }

  private static string Dotnet => Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host
    ? host : Process.GetCurrentProcess().MainModule!.FileName;

  private static string Z3 => Path.Combine(AppContext.BaseDirectory, "z3", "bin",
    "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : ""));
}
