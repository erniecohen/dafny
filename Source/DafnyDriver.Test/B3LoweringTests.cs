using System.Collections.Concurrent;
using System.Diagnostics;
using System.Text.RegularExpressions;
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
    const string program = "function F(x: int): int;\nfunction {:bvbuiltin \"bvneg\"} Neg(x: bv8): bv8;\naxiom {0} ==> F(1) == 1;\n" +
                           "procedure Q(); implementation Q() { assert F(1) == 1; }";
    // Natively the axiom is used, so only the lowering is compared here.
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program.Replace("{0}", "Neg(0bv8) == 0bv8"))).Outcome);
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

  /// <summary>A proven identity is lowered to its argument: the call is gone from the check.</summary>
  [Fact]
  public void AProvenIdentityIsLoweredAway() {
    var lowered = Lowered("function {:identity} G(x: int): int { x }\nprocedure Q(y: int); implementation Q(y: int) { assert G(y) == y; }");
    Assert.Contains("check (V.y == V.y)", lowered);
  }

  /// <summary>
  /// A conditional whose guard is a variable and whose branch starts with a parenthesis
  /// (https://github.com/erniecohen/dafny/issues/771). B3 writes no keyword between the guard and the branch, so a
  /// bare guard would read as a call of the variable, and B3 would reject the program. With a false control.
  /// </summary>
  [Fact]
  public async Task AConditionalWithAVariableGuardAndAParenthesizedBranchIsLowered() {
    const string program = "procedure Q(c: bool, x: int); implementation Q(c: bool, x: int) { assert {0}; }";
    await Agree(program.Replace("{0}", "(if c then (x + 1) else x) >= x"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "(if c then (x + 1) else x) > x"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "(if c then (if c then (x + 1) else x) else (x - 1)) != x"), VerificationOutcome.Verified);
    Assert.Contains("(if (V.c) (V.x + 1) else V.x)", Lowered(program.Replace("{0}", "(if c then (x + 1) else x) >= x")));
  }

  /// <summary>
  /// The unique constants of one type are pairwise distinct, as in Boogie (https://github.com/erniecohen/dafny/issues/771).
  /// Controls: constants that are not unique, or of which only one is unique, are not known to differ; distinct
  /// constants say nothing about the values of other symbols; and they make nothing false.
  /// </summary>
  [Fact]
  public async Task UniqueConstantsOfOneTypeAreDistinct() {
    const string declarations = "type T; type S; const unique a: T; const unique b: T; const unique c: T; const d: T; const e: T;\n" +
                                "const unique s: S; const unique t: S; const unique i: int; const unique j: int;\n";
    const string check = "procedure Q(x: T); implementation Q(x: T) { assert {0}; }";
    var program = declarations + check;
    await Agree(program.Replace("{0}", "a != b && b != c && a != c"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "s != t && i != j"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "a != b && s != t"), VerificationOutcome.Verified);
    // Not unique, or only one of the two unique.
    await Agree(program.Replace("{0}", "d != e"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "a != d"), VerificationOutcome.Failed);
    // A variable of the type may equal any of them.
    await Agree(program.Replace("{0}", "x != a"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "x == a || x == b"), VerificationOutcome.Failed);
    // Vacuity.
    await Agree(program.Replace("{0}", "false"), VerificationOutcome.Failed);
    var lowered = Lowered(program.Replace("{0}", "a != b && s != t && d != e"));
    Assert.Contains("function G.unique0(G.p0: T.T): int", lowered);
    Assert.Contains("axiom (G.unique0(C.a()) == 0)", lowered);
    Assert.Contains("axiom (G.unique0(C.b()) == 1)", lowered);
    Assert.Contains("function G.unique1(G.p0: T.S): int", lowered);
    Assert.Contains("axiom (G.unique1(C.s()) == 0)", lowered);
    Assert.DoesNotContain("C.d()) ==", lowered);
    Assert.DoesNotContain("C.e()) ==", lowered);
  }

  // M1 (https://github.com/erniecohen/dafny/issues/121): canonical names and nominal sorts.

  /// <summary>
  /// Distinct Boogie names stay distinct: each of these would collide with another under a mangling that
  /// replaced every other character by one character, or that kept <c>$</c>, the escape character, in either
  /// form of escape.
  /// </summary>
  [Fact]
  public async Task CanonicalNamesAreInjective() {
    const string program = "const a#b: int; const a_b: int; const a.b: int; const a$hb: int; const a$0023b: int;\n" +
                           "axiom a#b == 1; axiom a_b == 2; axiom a.b == 3; axiom a$hb == 4; axiom a$0023b == 5;\n" +
                           "procedure Q(); implementation Q() { assert {0}; }";
    await Agree(program.Replace("{0}", "a#b == 1 && a_b == 2 && a.b == 3 && a$hb == 4 && a$0023b == 5"),
      VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "a#b == 2"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "a$hb == 1"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "a$0023b == 1"), VerificationOutcome.Failed);
    Assert.Equal("a$hb", B3Names.Encode("a#b"));
    Assert.Equal("a$sh$0001", B3Names.Encode("a$h\u0001"));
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

  /// <summary>
  /// A global variable of a modeled sort is modeled (P5), and <c>old</c> reads its value on entry; one of a sort
  /// that is not modeled is not, so a check over it is unsupported.
  /// </summary>
  [Fact]
  public async Task GlobalVariablesOfModeledSortsAreModeled() {
    const string program = "var g: int; procedure Q(); modifies g;\nimplementation Q() { g := g + 1; assert {0}; }";
    foreach (var check in new[] { "g == old(g) + 1", "g >= 0 ==> g >= 0", "old(g) == old(g)", "old(g + 1) == g" }) {
      await Agree(program.Replace("{0}", check), VerificationOutcome.Verified);
    }
    foreach (var check in new[] { "g == old(g)", "old(g) == g + 1", "g >= 0" }) {
      await Agree(program.Replace("{0}", check), VerificationOutcome.Failed);
    }
    const string unmodeled = "type C _; var r: C int; procedure Q(); modifies r;\nimplementation Q() { assert r == r; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(unmodeled));
    Assert.Equal(VerificationOutcome.Unsupported, (await Verify(unmodeled)).Outcome);
  }

  /// <summary>A B3 program too large for the worker's frame is not proved, and never truncated.</summary>
  [Fact]
  public async Task AProgramOverTheFrameLimitIsUnsupported() {
    // A chain of four constants whose names are so long that the program, with the axioms relevant to the
    // check, is larger than the frame. (Native Boogie is not run: the case is only about the frame.)
    var names = Enumerable.Range(0, 4).Select(i => $"k{i}_" + new string('x', Protocol.MaxFrameBytes / 6)).ToList();
    var program = string.Join("\n", names.Select(name => $"const {name}: int;")) + "\n" +
                  string.Join("\n", Enumerable.Range(0, names.Count - 1).Select(i => $"axiom {names[i]} == {names[i + 1]};")) +
                  $"\nprocedure Q(); implementation Q() {{ assert {names[0]} == {names[^1]}; }}";
    var result = await Verify(program);
    var obligation = Assert.Single(result.Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains($"over the worker's limit of {Protocol.MaxFrameBytes}", obligation.Reason);
  }

  /// <summary>The B3 program of the first obligation of the program's one implementation.</summary>
  private static string Lowered(string text, bool shareLambdaTemplates = true, int obligation = 0, int joinThreshold = -1) =>
    Lowering(text, shareLambdaTemplates, obligation, joinThreshold).Program!.ReplaceLineEndings("\n");

  /// <summary>
  /// The lowering of one obligation, by default the first, of the program's one implementation. It holds nothing that
  /// leads to no check, so what follows a check is seen in the lowering of a later obligation.
  /// </summary>
  private static B3LoweredObligation Lowering(string text, bool shareLambdaTemplates = true, int obligation = 0,
    int joinThreshold = -1) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    BeyondTheParser(program);
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    return Lowering(program, shareLambdaTemplates, obligation, joinThreshold);
  }

  private static B3LoweredObligation Lowering(Bpl.Program program, bool shareLambdaTemplates = true, int obligation = 0,
    int joinThreshold = -1) {
    var lowering = new B3Lowering(program, Assert.Single(program.Implementations), shareLambdaTemplates, prune: false,
      joinThreshold: joinThreshold);
    Assert.Null(lowering.Unsupported);
    var lowered = lowering.Lower(obligation);
    Assert.Null(lowered.Unsupported);
    return lowered;
  }


  // M2 (https://github.com/erniecohen/dafny/issues/121): typed expressions, the attribute and builtin table.

  private const string Positive = "x > -1";
  private const string Negative = "x > 1";

  /// <summary>
  /// One row per honored or ignored attribute, each on a place where Dafny's translation or Boogie puts it.
  /// <c>{A}</c> is the attribute and <c>{C}</c> the checked condition. Each program assumes <c>x &gt; 0</c>, so
  /// the positive condition holds and the negative one does not.
  /// </summary>
  public static TheoryData<string, string> AcceptedAttributes => new() {
    // On the assertion.
    { "id", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:id \"a\"} {C}; }" },
    { "captureState", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:captureState \"s\"} {C}; }" },
    { "subsumption", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:subsumption 0} {C}; }" },
    { "split_here", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:split_here} {C}; }" },
    { "split", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:split} {C}; }" },
    { "isolate", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:isolate} {C}; }" },
    { "focus", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:focus} {C}; }" },
    { "partition", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:partition} {C}; }" },
    { "error", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:error \"e\"} {C}; }" },
    { "msg", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:msg \"m\"} {C}; }" },
    { "start_checking_here", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:start_checking_here} {C}; }" },
    // On the assumption, which is kept.
    { "minimize", "procedure Q(x: int); implementation Q(x: int) { assume {:minimize x} x > 0; assert {C}; }" },
    { "maximize", "procedure Q(x: int); implementation Q(x: int) { assume {:maximize x} x > 0; assert {C}; }" },
    { "partition (assume)", "procedure Q(x: int); implementation Q(x: int) { assume {:partition} x > 0; assert {C}; }" },
    // On the procedure and the implementation.
    { "verboseName", "procedure {:verboseName \"V\"} Q(x: int); implementation {:verboseName \"V\"} Q(x: int) { assume x > 0; assert {C}; }" },
    { "checksum", "procedure {:checksum \"c\"} Q(x: int); implementation {:checksum \"c\"} Q(x: int) { assume x > 0; assert {C}; }" },
    { "vcs_split_on_every_assert", "procedure Q(x: int); implementation {:vcs_split_on_every_assert} Q(x: int) { assume x > 0; assert {C}; }" },
    { "isolate_assertions", "procedure Q(x: int); implementation {:isolate_assertions} Q(x: int) { assume x > 0; assert {C}; }" },
    { "allow_path_isolation", "procedure Q(x: int); implementation {:allow_path_isolation} Q(x: int) { assume x > 0; assert {C}; }" },
    { "vcs_max_cost", "procedure Q(x: int); implementation {:vcs_max_cost 1} Q(x: int) { assume x > 0; assert {C}; }" },
    { "vcs_max_keep_going_splits", "procedure Q(x: int); implementation {:vcs_max_keep_going_splits 1} Q(x: int) { assume x > 0; assert {C}; }" },
    { "vcs_max_splits", "procedure Q(x: int); implementation {:vcs_max_splits 1} Q(x: int) { assume x > 0; assert {C}; }" },
    { "testEntry", "procedure {:testEntry} Q(x: int); implementation Q(x: int) { assume x > 0; assert {C}; }" },
    { "testInline", "procedure {:testInline 1} Q(x: int); implementation Q(x: int) { assume x > 0; assert {C}; }" },
    { "timeLimit", "procedure Q(x: int); implementation {:timeLimit 60} Q(x: int) { assume x > 0; assert {C}; }" },
    { "rlimit", "procedure Q(x: int); implementation {:rlimit 100000000} Q(x: int) { assume x > 0; assert {C}; }" },
    { "smt_option", "procedure Q(x: int); implementation {:smt_option \"smt.case_split\", 3} Q(x: int) { assume x > 0; assert {C}; }" },
    { "verify", "procedure {:verify true} Q(x: int); implementation Q(x: int) { assume x > 0; assert {C}; }" },
    { "extern", "procedure {:extern} Q(x: int); implementation Q(x: int) { assume x > 0; assert {C}; }" },
    // On a quantifier, a function or an axiom that the check needs.
    { "weight", "function f(y: int): int; axiom (forall y: int :: {:weight 3} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "qid", "function f(y: int): int; axiom (forall y: int :: {:qid \"q\"} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "skolemid", "function f(y: int): int; axiom (forall y: int :: {:skolemid \"s\"} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "trigger", "function f(y: int): int; axiom (forall y: int :: {:trigger f(y)} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "nopats", "function f(y: int): int; function g(y: int): int;\naxiom (forall y: int :: {:nopats g(y)} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "never_pattern", "function {:never_pattern} f(y: int): int; function g(y: int): int; axiom (forall y: int :: {g(y)} f(y) == y && g(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume g(x) > 0 && f(x) > 0; assert {C}; }" },
    { "include_dep", "function f(y: int): int; axiom {:include_dep} (forall y: int :: {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "keep", "function f(y: int): int; axiom {:keep} (forall y: int :: {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "inline (function)", "function {:inline} f(y: int): int { y }\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "identity", "function {:identity} f(y: int): int { y }\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "extern (function)", "function {:extern} f(y: int): int; axiom (forall y: int :: {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "always_assume", "procedure P(y: int) returns (r: int); free ensures {:always_assume} r == y;\nprocedure Q(x: int); implementation Q(x: int) { var z: int; call z := P(x); assume z > 0; assert {C}; }" },
  };

  /// <summary>
  /// Each honored or ignored attribute leaves the meaning alone: the true check verifies and the false one
  /// fails, natively and under B3, and the table lists the attribute.
  /// </summary>
  [Theory]
  [MemberData(nameof(AcceptedAttributes))]
  public async Task AnAcceptedAttributeKeepsTheMeaning(string row, string template) {
    var name = row.Split(' ')[0];
    Assert.NotEqual(B3Disposition.Rejected, B3Attributes.Disposition(name));
    await Agree(template.Replace("{C}", Positive), VerificationOutcome.Verified);
    await Agree(template.Replace("{C}", Negative), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Dafny warns about exactly the splitting attributes that its translation passes on (issue 906). {:partition} and
  /// {:allow_path_isolation} cannot be written in Dafny.
  /// </summary>
  [Fact]
  public void DafnyWarnsAboutTheSplittingAttributes() {
    var splitting = B3Attributes.Table.Values.Where(rule => rule.Effect == B3Attributes.Table["split_here"].Effect)
      .Select(rule => rule.Name).Except(["partition", "allow_path_isolation"]);
    Assert.Equal(splitting.Order(), B3SplittingAttributeWarning.Names.Keys.Order());
  }

  /// <summary>
  /// A rejected attribute on each place it can occur, with what that place becomes: <c>check</c>, the check
  /// is unsupported; <c>assumption</c>, what it carries is dropped and recorded as a loss, so the positive
  /// check fails; <c>implementation</c>, the whole implementation is unsupported.
  /// </summary>
  public static TheoryData<string, string, string> RejectedAttributes => new() {
    { "assert", "check", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert {:frobnicate} {C}; }" },
    { "checked ensures", "check", "procedure Q(x: int) returns (r: int); ensures {:frobnicate} r > 0 ==> {C};\nimplementation Q(x: int) returns (r: int) { assume x > 0; }" },
    { "checked requires of a callee", "check", "procedure P(x: int); requires {:frobnicate} {C};\nprocedure Q(x: int); implementation Q(x: int) { assume x > 0; call P(x); }" },
    { "function", "check", "function {:frobnicate} f(y: int): int;\nprocedure Q(x: int); implementation Q(x: int) { assume x > 0; assert f(x) == f(x) && {C}; }" },
    { "builtin function", "check", "function {:builtin \"+\"} f(y: int, z: int): int;\nprocedure Q(x: int); implementation Q(x: int) { assume x > 0; assert f(x, 0) == x && {C}; }" },
    { "constant", "check", "const {:frobnicate} k: int;\nprocedure Q(x: int); implementation Q(x: int) { assume x > 0; assert k == k && {C}; }" },
    { "type", "check", "type {:frobnicate} T; const k: T;\nprocedure Q(x: int); implementation Q(x: int) { assume x > 0; assert k == k && {C}; }" },
    { "local variable", "check", "procedure Q(x: int); implementation Q(x: int) { var {:frobnicate} y: int; assume x > 0; y := x; assert y == x && {C}; }" },
    { "assumption variable", "check", "procedure Q(x: int); implementation Q(x: int) { var {:assumption} y: bool; assume x > 0; assert (y || !y) && {C}; }" },
    { "quantifier in a check", "check", "procedure Q(x: int); implementation Q(x: int) { assume x > 0; assert (forall y: int :: {:frobnicate} y == y) && {C}; }" },
    { "assume", "assumption", "procedure Q(x: int); implementation Q(x: int) { assume {:frobnicate} x > 0; assert {C}; }" },
    { "assume (assumption variable)", "assumption", "procedure Q(x: int); implementation Q(x: int) { assume {:assumption_variable_initialization} x > 0; assert {C}; }" },
    { "requires", "assumption", "procedure Q(x: int); requires {:frobnicate} x > 0;\nimplementation Q(x: int) { assert {C}; }" },
    { "free ensures of a callee", "assumption", "procedure P(y: int) returns (r: int); free ensures {:frobnicate} {:always_assume} r == y;\nprocedure Q(y: int); implementation Q(y: int) { var x: int; assume y > 0; call x := P(y); assert {C}; }" },
    { "axiom", "assumption", "function f(y: int): int; axiom {:frobnicate} (forall y: int :: {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "quantifier in an axiom", "assumption", "function f(y: int): int; axiom (forall y: int :: {:frobnicate} {f(y)} f(y) == y);\nprocedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert {C}; }" },
    { "builtin function in an assumption", "assumption", "function {:builtin \"+\"} f(y: int, z: int): int;\nprocedure Q(x: int); implementation Q(x: int) { assume f(x, 0) > 0; assert {C}; }" },
    { "implementation", "implementation", "procedure Q(x: int); implementation {:frobnicate} Q(x: int) { assume x > 0; assert {C}; }" },
    { "procedure", "implementation", "procedure {:frobnicate} Q(x: int); implementation Q(x: int) { assume x > 0; assert {C}; }" },
    { "call", "implementation", "procedure P(); procedure Q(x: int); implementation Q(x: int) { assume x > 0; call {:frobnicate} P(); assert {C}; }" },
  };

  [Theory]
  [MemberData(nameof(RejectedAttributes))]
  public async Task ARejectedAttributeFailsClosed(string row, string effect, string template) {
    Assert.NotNull(row);
    var positive = template.Replace("{C}", Positive);
    var negative = template.Replace("{C}", Negative);
    if (!row.Contains("builtin") && !row.Contains("assumption variable")) {
      Assert.Contains("{:frobnicate}", template);
      Assert.False(B3Attributes.Table.ContainsKey("frobnicate"));
    }
    Assert.Equal(VerificationOutcome.Verified, await Native(positive));
    Assert.Equal(VerificationOutcome.Failed, await Native(negative));
    var positiveResult = await Verify(positive, wholeImplementationMayBeUnsupported: true);
    var negativeResult = await Verify(negative, wholeImplementationMayBeUnsupported: true);
    switch (effect) {
      case "check":
        Assert.Equal(VerificationOutcome.Unsupported, positiveResult.Outcome);
        Assert.Equal(VerificationOutcome.Unsupported, negativeResult.Outcome);
        Assert.Contains(positiveResult.Obligations, o => o.Outcome == Outcome.Unsupported &&
                                                         o.Reason!.Contains("attribute {:"));
        break;
      case "assumption":
        Assert.Equal(VerificationOutcome.Failed, positiveResult.Outcome);
        Assert.Equal(VerificationOutcome.Failed, negativeResult.Outcome);
        Assert.Contains(Lowering(positive).Losses, loss => loss.Contains("attribute {:"));
        break;
      case "implementation":
        Assert.Contains("attribute {:", positiveResult.Unsupported);
        Assert.Equal(VerificationOutcome.Unsupported, positiveResult.Outcome);
        Assert.Equal(VerificationOutcome.Unsupported, negativeResult.Outcome);
        break;
      default:
        throw new ArgumentException(effect);
    }
  }

  /// <summary>Natively, an axiom marked <c>{:ignore}</c> is not used, so B3 must not use it either.</summary>
  [Fact]
  public async Task AnIgnoredAxiomIsNotUsed() {
    const string program = "function f(y: int): int; axiom {:ignore} (forall y: int :: {f(y)} f(y) == y);\n" +
                           "procedure Q(x: int); implementation Q(x: int) { assume f(x) > 0; assert x > 0; }";
    await Agree(program, VerificationOutcome.Failed);
    // Control: without the attribute, both use the axiom.
    await Agree(program.Replace("{:ignore} ", ""), VerificationOutcome.Verified);
    // Boogie's program itself hides a declaration marked {:ignore}, so the lowering never sees this axiom;
    // the table's rejection covers an AST that carries the attribute anyway.
    Assert.Equal(B3Disposition.Rejected, B3Attributes.Disposition("ignore"));
  }

  /// <summary>
  /// Natively, <c>{:selective_checking}</c> without <c>{:start_checking_here}</c> assumes every assertion
  /// instead of checking it. B3 ignores the attribute and checks them all: stricter, never weaker.
  /// </summary>
  [Fact]
  public async Task SelectiveCheckingOnlyMakesB3Stricter() {
    const string program = "procedure {:selective_checking} Q(x: int); implementation Q(x: int) { assume x > 0; assert x > 1; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program)).Outcome);
  }

  /// <summary>
  /// A builtin function is never lowered as the identity, nor as an uninterpreted symbol: a check that uses
  /// one is unsupported, with the builtin named. Treated as the identity, <c>n(1) == 1</c> would verify;
  /// natively it fails.
  /// </summary>
  [Fact]
  public async Task ABuiltinIsNeverTheIdentity() {
    const string program = "function {:builtin \"-\"} {:identity} n(x: int): int;\naxiom (forall x: int :: n(x) == x);\n" +
                           "procedure Q(); implementation Q() { assert n(1) == 1; }";
    var result = await Verify(program);
    var obligation = Assert.Single(result.Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("the function n: it carries the attribute {:builtin}", obligation.Reason);
  }

  /// <summary>
  /// An expression the lowering does not know fails explicitly, with the construct named: a read of a
  /// polymorphic map and a quantifier over types.
  /// </summary>
  [Theory]
  [InlineData("pm()[x] == pm()[x]", "the polymorphic map type")]
  [InlineData("(forall<T> y: T :: y == y)", "a quantifier over types")]
  public async Task AnUnknownNodeFailsExplicitly(string condition, string reason) {
    var program = "function pm(): <a>[a]int; procedure Q(x: int); implementation Q(x: int) { assert " + condition + "; }";
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains(reason, obligation.Reason);
  }

  /// <summary>Every operator the fragment has, over every kind of modeled sort, with a true and a false check.</summary>
  [Theory]
  [InlineData("(if b then u else v) == u || (if b then u else v) == v", "(if b then u else v) == u")]
  [InlineData("(var w := u; w == u)", "(var w := u; w == v)")]
  [InlineData("(exists w: T :: w == u)", "(forall w: T :: w == u)")]
  [InlineData("(b <==> c) == ((b ==> c) && (c ==> b))", "(b <==> c) == (b || c)")]
  [InlineData("u != v ==> !(u == v)", "u != v")]
  [InlineData("(x div 2) * 2 + x mod 2 == x && -(-x) == x", "x div 2 < x")]
  [InlineData("(x < y || x >= y) && (x <= y || x > y)", "x < y")]
  public async Task EveryOperatorOverEveryModeledSort(string positive, string negative) {
    const string program = "type T; procedure Q(x: int, y: int, b: bool, c: bool, u: T, v: T);\n" +
                           "implementation Q(x: int, y: int, b: bool, c: bool, u: T, v: T) { assert {0}; }";
    await Agree(program.Replace("{0}", positive), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", negative), VerificationOutcome.Failed);
  }

  [Theory]
  [InlineData("r + 0.01 == -1.19", "r + 0.01 == -1.2")]
  [InlineData("r - 0.01 == -1.21", "r - 0.01 == -1.19")]
  [InlineData("r * r == 1.44", "r * r == 1.2")]
  [InlineData("-r == 1.2", "-r == -1.2")]
  [InlineData("r < 0.0 && r <= -1.2 && 0.0 > r && -1.2 >= r", "r < -1.2")]
  [InlineData("r / 2.0 == -0.6", "r / 2.0 == -1.0")]
  [InlineData("r / 2 == -0.6", "r / 2 == 0.0")]
  [InlineData("3 / r == -2.5", "3 / r == 2.5")]
  [InlineData("1 / 2 == 0.5", "1 / 2 == 0.0")]
  [InlineData("int(r) == -2", "int(r) == -1")]
  [InlineData("real(n) == -3.0", "real(n) == 3.0")]
  [InlineData("n div 2 == -2 && n mod 2 == 1 && n div -2 == 2 && n mod -2 == 1", "n div 2 == -1")]
  [InlineData("10000000000000000.0000000000000001 > 10000000000000000.0",
    "10000000000000000.0000000000000001 == 10000000000000000.0")]
  public async Task NativeNumbersAgreeOnPositiveNegativeAndVacuityControls(string positive, string negative) {
    const string program = "procedure Q(r: real, n: int); requires r == -1.2 && n == -3;\n" +
                           "implementation Q(r: real, n: int) { assert {0}; }";
    await Agree(program.Replace("{0}", positive), VerificationOutcome.Verified);
    var falseCheck = program.Replace("{0}", negative);
    Assert.Equal(VerificationOutcome.Failed, await Native(falseCheck));
    Assert.Equal(Outcome.Failed, Assert.Single((await Verify(falseCheck)).Obligations).Outcome);
    var vacuity = program.Replace("{0}", $"{positive}; assert false");
    Assert.Equal(VerificationOutcome.Failed, await Native(vacuity));
    Assert.Equal(new[] { Outcome.Proved, Outcome.Failed }, (await Verify(vacuity)).Obligations.Select(o => o.Outcome));
  }

  [Fact]
  public void ARealLiteralWithSignedMantissaHasTheSameSignInB3() {
    const string text = "procedure Q(); implementation Q() { assert 1.2 == -1.2; }";
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var command = Assert.IsType<Bpl.AssertCmd>(Assert.Single(
      Assert.Single(program.Implementations).StructuredStmts.BigBlocks[0].simpleCmds));
    var equality = Assert.IsType<Bpl.NAryExpr>(command.Expr);
    equality.Args[0] = new Bpl.LiteralExpr(Bpl.Token.NoToken, Microsoft.BaseTypes.BigDec.FromString("-1.2"));
    Assert.Contains("check ((- 1.2) == (- 1.2))", Lowering(program).Program);
  }

  [Fact]
  public void ARealExpressionKeepsItsNativeSortAndOperators() {
    var lowered = Lowered("procedure Q(x: real, n: int); implementation Q(x: real, n: int) { " +
      "assert -x + 0.001 < 1 / x && x / n < 2.0 && real(int(x)) <= x; }");
    Assert.Contains("V.x: real", lowered);
    Assert.Contains("((- V.x) + 0.001) < (@to_real(1) / V.x)", lowered);
    Assert.Contains("(V.x / @to_real(V.n)) < 2.0", lowered);
    Assert.Contains("@to_real(@to_int(V.x)) <= V.x", lowered);
  }

  [Fact]
  public async Task ARealInterpretationComesFromTypedCoercionsOrBodies() {
    const string check = "procedure Q(x: real); implementation Q(x: real) { assert Int(x) == 7; }";
    await Agree("function Int(x: real): int { 7 }\n" + check, VerificationOutcome.Verified);
    var builtin = "function {:builtin \"to_int\"} Int(x: real): int;\n" + check;
    Assert.Equal(VerificationOutcome.Failed, await Native(builtin));
    var obligation = Assert.Single((await Verify(builtin)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("{:builtin}", obligation.Reason);
  }

  [Theory]
  [InlineData("bvnot", "x: bv8", "bv8", "F(240bv8) == 15bv8", "F(240bv8) == 240bv8")]
  [InlineData("bvand", "x: bv8, y: bv8", "bv8", "F(240bv8, 204bv8) == 192bv8", "F(240bv8, 204bv8) == 252bv8")]
  [InlineData("bvor", "x: bv8, y: bv8", "bv8", "F(240bv8, 204bv8) == 252bv8", "F(240bv8, 204bv8) == 60bv8")]
  [InlineData("bvxor", "x: bv8, y: bv8", "bv8", "F(240bv8, 204bv8) == 60bv8", "F(240bv8, 204bv8) == 252bv8")]
  [InlineData("bvadd", "x: bv8, y: bv8", "bv8", "F(255bv8, 1bv8) == 0bv8", "F(255bv8, 1bv8) == 1bv8")]
  [InlineData("bvsub", "x: bv8, y: bv8", "bv8", "F(0bv8, 1bv8) == 255bv8", "F(0bv8, 1bv8) == 0bv8")]
  [InlineData("bvmul", "x: bv8, y: bv8", "bv8", "F(192bv8, 2bv8) == 128bv8", "F(192bv8, 2bv8) == 64bv8")]
  [InlineData("bvudiv", "x: bv8, y: bv8", "bv8", "F(255bv8, 3bv8) == 85bv8", "F(255bv8, 3bv8) == 0bv8")]
  [InlineData("bvurem", "x: bv8, y: bv8", "bv8", "F(255bv8, 4bv8) == 3bv8", "F(255bv8, 4bv8) == 255bv8")]
  [InlineData("bvult", "x: bv8, y: bv8", "bool", "F(1bv8, 255bv8) && !F(1bv8, 1bv8)", "F(255bv8, 1bv8)")]
  [InlineData("bvule", "x: bv8, y: bv8", "bool", "F(1bv8, 255bv8) && F(1bv8, 1bv8)", "F(255bv8, 1bv8)")]
  [InlineData("bvugt", "x: bv8, y: bv8", "bool", "F(255bv8, 1bv8) && !F(1bv8, 1bv8)", "F(1bv8, 255bv8)")]
  [InlineData("bvuge", "x: bv8, y: bv8", "bool", "F(255bv8, 1bv8) && F(1bv8, 1bv8)", "F(1bv8, 255bv8)")]
  [InlineData("bvshl", "x: bv8, y: bv8", "bv8", "F(3bv8, 1bv8) == 6bv8 && F(3bv8, 8bv8) == 0bv8 && F(3bv8, 9bv8) == 0bv8", "F(3bv8, 8bv8) == 3bv8")]
  [InlineData("bvlshr", "x: bv8, y: bv8", "bv8", "F(128bv8, 1bv8) == 64bv8 && F(128bv8, 8bv8) == 0bv8 && F(128bv8, 9bv8) == 0bv8", "F(128bv8, 9bv8) == 64bv8")]
  [InlineData("(_ int2bv 8)", "x: int", "bv8", "F(-1) == 255bv8 && F(257) == 1bv8", "F(-1) == 1bv8")]
  [InlineData("bv2int", "x: bv8", "int", "F(255bv8) == 255", "F(255bv8) == -1")]
  [InlineData("(_ extract 5 2)", "x: bv8", "bv4", "F(167bv8) == 9bv4", "F(167bv8) == 7bv4")]
  [InlineData("concat", "x: bv3, y: bv5", "bv8", "F(5bv3, 1bv5) == 161bv8", "F(5bv3, 1bv5) == 13bv8")]
  [InlineData("ext_rotate_left", "x: bv8, n: bv8", "bv8", "F(129bv8, 9bv8) == 3bv8 && F(129bv8, 8bv8) == 129bv8", "F(129bv8, 9bv8) == 192bv8")]
  [InlineData("ext_rotate_right", "x: bv8, n: bv8", "bv8", "F(129bv8, 9bv8) == 192bv8 && F(129bv8, 0bv8) == 129bv8", "F(129bv8, 9bv8) == 3bv8")]
  [InlineData("ext_rotate_left", "x: bv1, n: bv1", "bv1", "F(1bv1, 1bv1) == 1bv1", "F(1bv1, 1bv1) == 0bv1")]
  public async Task ABitVectorBuiltinKeepsItsTypedMeaning(string builtin, string parameters, string result,
    string positive, string negative) {
    var program = $"function {{:bvbuiltin \"{builtin}\"}} F({parameters}): {result};\n" +
                  "procedure Q(); implementation Q() { assert {0}; }";
    await Agree(program.Replace("{0}", positive), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", negative), VerificationOutcome.Failed);
    var vacuity = program.Replace("{0}", $"{positive}; assert false");
    Assert.Equal(VerificationOutcome.Failed, await Native(vacuity));
    Assert.Equal(new[] { Outcome.Proved, Outcome.Failed }, (await Verify(vacuity)).Obligations.Select(o => o.Outcome));
  }

  [Theory]
  [InlineData("(x[6:2]) == 9bv4 && x[8:7] == 1bv1", "x[6:2] == 7bv4")]
  [InlineData("(x[6:2] ++ x[2:0]) == 39bv6", "(x[6:2] ++ x[2:0]) == 57bv6")]
  [InlineData("18446744073709551617bv67 != 1bv67", "18446744073709551617bv67 == 1bv67")]
  public async Task ABitVectorExpressionKeepsWidthsAndOrder(string positive, string negative) {
    const string program = "procedure Q(x: bv8); requires x == 167bv8;\n" +
                           "implementation Q(x: bv8) { assert {0}; }";
    await Agree(program.Replace("{0}", positive), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", negative), VerificationOutcome.Failed);
    var vacuity = program.Replace("{0}", $"{positive}; assert false");
    Assert.Equal(VerificationOutcome.Failed, await Native(vacuity));
    Assert.Equal(new[] { Outcome.Proved, Outcome.Failed }, (await Verify(vacuity)).Obligations.Select(o => o.Outcome));
  }

  [Theory]
  [InlineData("{:bvbuiltin \"bvadd\"}", "x: bv8, y: bv4", "bv8", "F(x, 0bv4) == x", "unsupported signature")]
  [InlineData("{:bvbuiltin \"bvult\"}", "x: bv8, y: bv8", "bv8", "F(x, x) == x", "unsupported signature")]
  [InlineData("{:bvbuiltin \"(_ extract 8 1)\"}", "x: bv8", "bv8", "F(x) == x", "unsupported signature")]
  [InlineData("{:bvbuiltin \"(_ int2bv 7)\"}", "x: int", "bv8", "F(0) == x", "unsupported signature")]
  [InlineData("{:bvbuiltin \"bvneg\"}", "x: bv8", "bv8", "F(x) == x", "unsupported signature")]
  [InlineData("{:bvbuiltin \"bvnot\"} {:unknown}", "x: bv8", "bv8", "F(x) == x", "malformed or unsupported")]
  [InlineData("{:bvbuiltin \"bvnot\"} {:bvbuiltin \"bvneg\"}", "x: bv8", "bv8", "F(x) == x", "malformed or unsupported")]
  [InlineData("{:bvbuiltin \"ext_rotate_left\"}", "x: bv3, n: bv3", "bv3", "F(1bv3, 0bv3) == 1bv3", "non-power-of-two width 3")]
  public async Task ABitVectorBuiltinRejectsUnsupportedInterpretations(string attribute, string parameters,
    string result, string check, string reason) {
    var program = $"function {attribute} F({parameters}): {result};\n" +
                  $"procedure Q(x: bv8); implementation Q(x: bv8) {{ assert {check}; }}";
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains(reason, obligation.Reason);
  }

  [Fact]
  public async Task ABitVectorUnsignedWrapperKeepsTheSourceAxiom() {
    const string program = """
      function {:bvbuiltin "bv2int"} native(b: bv8): int;
      function unsigned(b: bv8): int;
      axiom (forall b: bv8 :: {unsigned(b)} 0 <= unsigned(b) && unsigned(b) < 256 && unsigned(b) == native(b));
      procedure Q(x: bv8);
      implementation Q(x: bv8) { assert {0}; }
      """;
    await Agree(program.Replace("{0}", "0 <= unsigned(x) && unsigned(x) < 256 && unsigned(255bv8) == 255"),
      VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "unsigned(255bv8) == -1"), VerificationOutcome.Failed);
    var vacuity = program.Replace("{0}", "unsigned(255bv8) == 255; assert false");
    Assert.Equal(VerificationOutcome.Failed, await Native(vacuity));
    var obligations = (await Verify(vacuity)).Obligations;
    Assert.Equal(Outcome.Proved, obligations[0].Outcome);
    // The worker disables MBQI. It may return Unknown for this quantified satisfiable context.
    Assert.Contains(obligations[1].Outcome, new[] { Outcome.Failed, Outcome.Unknown });
    var ground = vacuity.Replace(
      "(forall b: bv8 :: {unsigned(b)} 0 <= unsigned(b) && unsigned(b) < 256 && unsigned(b) == native(b))",
      "0 <= unsigned(255bv8) && unsigned(255bv8) < 256 && unsigned(255bv8) == native(255bv8)");
    Assert.Equal(VerificationOutcome.Failed, await Native(ground));
    Assert.Equal(new[] { Outcome.Proved, Outcome.Failed }, (await Verify(ground)).Obligations.Select(o => o.Outcome));
  }

  [Fact]
  public async Task ABitVectorOfWidthZeroIsNotAnSmtSort() {
    const string program = "procedure Q(x: bv0); implementation Q(x: bv0) { assert x == x; }";
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("bv0", obligation.Reason);
  }

  [Fact]
  public async Task ABitVectorRotationWrapsItsCountAndBits() {
    const string program = """
      function {:bvbuiltin "ext_rotate_left"} L(x: bv8, n: bv8): bv8;
      function {:bvbuiltin "ext_rotate_right"} R(x: bv8, n: bv8): bv8;
      procedure Q();
      implementation Q() { assert L(129bv8, 9bv8) == 3bv8 && R(129bv8, 9bv8) == 192bv8; }
      """;
    await Agree(program, VerificationOutcome.Verified);
  }

  private const string Bindings = """
    function {:bvbuiltin "ext_rotate_left"} L(x: bv8, n: bv8): bv8;
    function {:bvbuiltin "ext_rotate_right"} R(x: bv8, n: bv8): bv8;
    function F(i: int): int;
    function P(b: bool, i: int): bool;
    var g: int;
    procedure Q(x: bv8); modifies g;
    implementation Q(x: bv8) { assert {0}; }
    """;

  /// <summary>
  /// A rotation binds its operands, and the vendored B3 halts on a variable bound inside the right-hand side of a
  /// binding (Incarnations.CreateForBoundVariables drops it). So nested rotations, a let in a let's right-hand side,
  /// also under old, and a quantifier there lower with no binder in any right-hand side, and prove as natively
  /// (positive controls).
  /// </summary>
  [Theory]
  [InlineData("L(R(x, 3bv8), 3bv8) == x")]
  [InlineData("L(L(L(x, 3bv8), 2bv8), 3bv8) == x")]
  [InlineData("R(L(x, (var n := 3bv8; n)), (var m := (var k := 3bv8; k); m)) == x")]
  [InlineData("(var a := (var b := x; L(b, 4bv8)); L(a, 4bv8)) == x")]
  [InlineData("(var a := old((var b := g; b + 1)); a == old(g) + 1)")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); p ==> F(0) > 0)")]
  [InlineData("(var p := (var q := (forall i: int :: {F(i)} F(i) > i); q); p ==> F(0) > 0)")]
  // A variable that stands for a quantifier, read in a later right-hand side: directly, twice, in a lambda, under
  // old and as a rotation's operand (https://github.com/erniecohen/dafny/issues/747).
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := p; q ==> F(0) > 0))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := p && p; (var r := q || q; r ==> F(0) > 0)))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var m := (lambda j: int :: p && j > 0); m[1] ==> F(0) > 0))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := old(p && g == g); q ==> F(0) > 0))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); R(L(x, (if p then 1bv8 else 2bv8)), (if p then 1bv8 else 2bv8)) == x)")]
  public async Task ABindingHoldsNoBinderInItsRightHandSide(string condition) {
    var program = Bindings.Replace("{0}", condition);
    var lowered = Lowered(program);
    Assert.DoesNotContain(":= ((val ", lowered);
    Assert.DoesNotContain(":= ((forall ", lowered);
    await Agree(program, VerificationOutcome.Verified);
  }

  /// <summary>Negative controls for the bindings above, and a vacuity control after the nested rotations.</summary>
  [Theory]
  [InlineData("L(L(x, 3bv8), 3bv8) == x")]
  [InlineData("(var a := (var b := x; L(b, 4bv8)); a) == x")]
  [InlineData("(var a := old((var b := g; b + 1)); a == old(g))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); p)")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := p; q))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := p && p; (var r := q || q; r ==> F(0) > 1)))")]
  [InlineData("(var p := (forall i: int :: {F(i)} F(i) > i); (var q := p; q || !q)); assert false")]
  [InlineData("L(R(x, 3bv8), 3bv8) == x; assert false")]
  public async Task ABindingWithoutABinderInItsRightHandSideStillFails(string condition) {
    var program = Bindings.Replace("{0}", condition);
    await Agree(program, VerificationOutcome.Failed);
    if (condition.EndsWith("assert false")) {
      // With a quantifier in the context, B3's solver may answer unknown.
      var outcomes = (await Verify(program)).Obligations.Select(o => o.Outcome).ToList();
      Assert.Equal(Outcome.Proved, outcomes[0]);
      Assert.Contains(outcomes[1], condition.Contains("forall") ? [Outcome.Failed, Outcome.Unknown] : [Outcome.Failed]);
    }
  }

  // Issue 783: quantifiers over no variables. EmptyBinders empties each binder of the variable "none".
  private const string EmptyBinderDeclarations =
    """
    function P(): bool; function L(n: int): bool; function F(n: int): int;
    axiom (forall none: int :: {P()} P() ==> (exists k: int :: {L(k)} L(k) && k > 0));
    axiom (forall none: int :: {P()} (exists k: int :: {L(k)} L(k) && k > 0) ==> P());
    type A; function Nil<T>(): T; function G<T>(x: T): int;
    axiom (forall<T> :: {Nil(): T} G(Nil(): T) == 3);
    procedure Q(x: int, p: bool);
    implementation Q(x: int, p: bool) { {0} }
    """;

  /// <summary>
  /// A quantifier over no variables is its body, as natively: in an axiom (the form of Dafny's axioms for an extreme
  /// predicate without parameters), in an axiom over types only, in a check, and in a binding's right-hand side,
  /// where what the body binds is treated as anywhere else.
  /// </summary>
  [Theory]
  [InlineData("assume L(3); assert P();")]
  [InlineData("assume P(); assert (exists k: int :: {L(k)} L(k));")]
  [InlineData("assert G(Nil(): A) == 3;")]
  [InlineData("assert (forall none: int :: p || !p);")]
  [InlineData("assert (exists none: int :: p || !p);")]
  [InlineData("assume (forall none: int :: x > 1); assert (exists none: int :: {F(x)} x > 0);")]
  [InlineData("assert (var a := (forall none: int :: (forall i: int :: {F(i)} F(i) > i)); a ==> F(0) > 0);")]
  [InlineData("assert (var a := (exists none: int :: (var b := x; b == x)); a);")]
  public async Task AQuantifierOverNoVariablesIsItsBody(string body) {
    var program = EmptyBinderDeclarations.Replace("{0}", body);
    Assert.DoesNotMatch(@"\((forall|exists) +(pattern|\()", Lowered(program));
    await Agree(program, VerificationOutcome.Verified);
  }

  /// <summary>Negative controls for the quantifiers above, and a vacuity control after the axioms are used.</summary>
  [Theory]
  [InlineData("assert P();")]
  [InlineData("assume L(0); assert P();")]
  [InlineData("assume P(); assert L(3);")]
  [InlineData("assert G(Nil(): A) == 4;")]
  [InlineData("assert (forall none: int :: p);")]
  [InlineData("assert (exists none: int :: p);")]
  [InlineData("assert !(forall none: int :: p);")]
  [InlineData("assert !(exists none: int :: p);")]
  [InlineData("assume L(3); assert P(); assert G(Nil(): A) == 3; assert false;")]
  public async Task AQuantifierOverNoVariablesSaysNothingMore(string body) {
    var program = EmptyBinderDeclarations.Replace("{0}", body);
    await Agree(program, VerificationOutcome.Failed);
    if (body.EndsWith("assert false;")) {
      var outcomes = (await Verify(program)).Obligations.Select(o => o.Outcome).ToList();
      Assert.Equal([Outcome.Proved, Outcome.Proved], outcomes.Take(2));
      // Not proved: with a quantified axiom in the goal, the solver may answer unknown.
      Assert.Contains(Assert.Single(outcomes.Skip(2)), new[] { Outcome.Failed, Outcome.Unknown });
    }
  }

  /// <summary>A map type without indexes, which Boogie's syntax allows, is not modeled, and says so.</summary>
  [Fact]
  public async Task AMapWithoutIndexesIsNotModeled() {
    const string program = "function H(): []int;\nprocedure Q(); implementation Q() { assert H()[:= 1][] == 1; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("the map type without indexes", obligation.Reason);
  }

  /// <summary>
  /// Under free-variable lifting a lambda takes its captures as arguments, so one that captures a variable bound to
  /// a quantifier contains the quantifier too. With a false and a vacuity control.
  /// </summary>
  [Theory]
  [InlineData("m[1] ==> F(0) > 0))", VerificationOutcome.Verified)]
  [InlineData("m[1]))", VerificationOutcome.Failed)]
  [InlineData("m[1] ==> F(0) > 0)); assert false", VerificationOutcome.Failed)]
  public async Task ACapturedQuantifierIsNotBoundUnderFreeVariableLifting(string body, VerificationOutcome expected) {
    var program = Bindings.Replace("{0}",
      "(var p := (forall i: int :: {F(i)} F(i) > i); (var m := (lambda j: int :: p && j > 0); " + body);
    Assert.Equal(expected, (await Verify(program, freeVarLambdaLifting: true)).Outcome);
  }

  /// <summary>
  /// A trigger that reads a variable bound to a quantifier is dropped, since a pattern cannot contain a quantifier:
  /// the solver would reject it, which was a tool error. With a false control.
  /// </summary>
  [Fact]
  public async Task ATriggerThatReadsASubstitutedQuantifierIsDropped() {
    const string condition = "(var p := (forall i: int :: {F(i)} F(i) > i); P(p, 1) ==> (exists j: int :: {P(p, j)} P(p, j)))";
    Assert.DoesNotContain("pattern F.P(", Lowered(Bindings.Replace("{0}", condition)));
    await Agree(Bindings.Replace("{0}", condition), VerificationOutcome.Verified);
    await Agree(Bindings.Replace("{0}", condition.Replace("P(p, j)))", "P(p, j) && j > 1))")), VerificationOutcome.Failed);
  }

  /// <summary>
  /// A conservative loss of the substitution: each use of a variable bound to a quantifier is a copy, whose bound
  /// variables B3 names afresh, so Z3 relates two uses only by instantiating the quantifier. One without a usable
  /// trigger is not known to equal itself. Natively this verifies; under B3 it fails, never the reverse. Two
  /// quantifiers written out fail natively too.
  /// </summary>
  [Fact]
  public async Task TwoUsesOfASubstitutedQuantifierWithoutATriggerAreNotRelated() {
    const string quantifier = "(forall i: int :: g div 7 == i)";
    var program = Bindings.Replace("{0}", $"(var p := {quantifier}; p || !p)");
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program)).Outcome);
    await Agree(Bindings.Replace("{0}", $"{quantifier} || !{quantifier}"), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Substituting a right-hand side copies it at every use. A chain of lets that each read the previous one twice
  /// is unsupported, with its reason, once a value gets too large; a short chain verifies. Without a quantifier
  /// nothing is substituted, so the same long chain verifies.
  /// </summary>
  [Fact]
  public async Task ASubstitutedRightHandSideIsBounded() {
    static string Chain(int length, string start) {
      var lets = string.Concat(Enumerable.Range(1, length).Select(i => $"(var p{i} := p{i - 1} && p{i - 1}; "));
      return $"(var p0 := {start}; {lets}p{length} ==> F(0) > 0{new string(')', length)})";
    }
    const string quantifier = "(forall i: int :: {F(i)} F(i) > i)";
    await Agree(Bindings.Replace("{0}", Chain(4, quantifier)), VerificationOutcome.Verified);
    await Agree(Bindings.Replace("{0}", Chain(40, "F(0) > 0")), VerificationOutcome.Verified);
    var obligation = Assert.Single((await Verify(Bindings.Replace("{0}", Chain(40, quantifier)))).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("too large to substitute for its variable", obligation.Reason);
  }

  [Theory]
  [InlineData("x[4:0] ++ y", "167bv8")]
  [InlineData("y ++ x[4:0]", "122bv8")]
  public void ABitVectorLambdaCapturesBothOperands(string expression, string value) {
    var program = "procedure Q(x: bv8, y: bv4); implementation Q(x: bv8, y: bv4) { " +
                  $"assert (lambda i: int :: {expression})[0] == {value}; }}";
    var lowered = Lowered(program, shareLambdaTemplates: false);
    Assert.Contains("G.lambda0(V.", lowered);
    Assert.Contains("@extract[3, 0]", lowered);
  }

  [Theory]
  [InlineData("F(a)[2:0] ++ 1bv2")]
  [InlineData("1bv2 ++ F(a)[2:0]")]
  public void ABitVectorOperationCarriesTypeInstancesFromItsOperands(string expression) {
    const string program = "type A; function F<T>(x: T): bv4;\n" +
                           "axiom {:include_dep} (forall<T> a: T :: ({0}) != 0bv4);\n" +
                           "procedure Q(a: A); implementation Q(a: A) { assert F(a) == F(a); }";
    var lowered = Lowered(program.Replace("{0}", expression));
    Assert.Contains("axiom (forall", lowered);
    Assert.Contains("@extract[1, 0]", lowered);
  }

  [Theory]
  [InlineData("F(0bv4)[2:0] ++ 1bv2")]
  [InlineData("1bv2 ++ F(0bv4)[2:0]")]
  public void ABitVectorOperandKeepsAReferencedAxiom(string expression) {
    const string program = "function F(x: bv4): bv4; axiom {:include_dep} ({0}) != 0bv4;\n" +
                           "procedure Q(x: bv4); implementation Q(x: bv4) { assert F(x) == F(x); }";
    Assert.Contains("axiom (@concat(", Lowered(program.Replace("{0}", expression)));
  }

  [Theory]
  [InlineData("F((forall i: int :: {G(i)} G(i) == i))[2:0] ++ 1bv2")]
  [InlineData("1bv2 ++ F((forall i: int :: {G(i)} G(i) == i))[2:0]")]
  public void ABitVectorOperandKeepsTheRelevanceOfANestedTrigger(string expression) {
    const string program = "function F(b: bool): bv4; function G(i: int): int; axiom ({0}) != 0bv4;\n" +
                           "procedure Q(i: int); implementation Q(i: int) { assert F(true) == F(true) {1}; }";
    var fixture = program.Replace("{0}", expression);
    Assert.DoesNotContain("axiom", Lowered(fixture.Replace("{1}", "")));
    Assert.Contains("pattern F.G(", Lowered(fixture.Replace("{1}", "&& G(i) == G(i)")));
  }

  [Fact]
  public async Task ABitVectorBuiltinKeepsItsSourceDependencies() {
    const string program = """
      const c: int;
      function {:bvbuiltin "bvnot"} N(x: bv8): bv8 uses { axiom c == 1; }
      procedure Q(x: bv8);
      implementation Q(x: bv8) { assert N(x) == N(x) ==> {0}; }
      """;
    Assert.Contains("axiom (C.c() == 1)", Lowered(program.Replace("{0}", "true")));
    await Agree(program.Replace("{0}", "c == 1"), VerificationOutcome.Verified);
    await Agree(program.Replace("{0}", "c == 2"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "false"), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Issue 767: a deeply nested term, such as the chain of sequence constructions of a long string literal, is
  /// lowered whole, not left arbitrary. The lowering gives up on a term too deep for its stack; it runs on a
  /// stack of its own (B3VerificationWork.LoweringStackBytes), whatever thread runs the work.
  /// </summary>
  [Fact]
  public async Task ADeeplyNestedTermIsLoweredWhole() {
    const int depth = 1000;
    static string Chain(int n) => string.Concat(Enumerable.Repeat("f(", n)) + "0" + new string(')', n);
    var program = $"function f(x: int): int;\nprocedure Q(); implementation Q() {{ var y: int; y := {Chain(depth)}; assert {{0}}; }}";
    var proved = await Verify(program.Replace("{0}", $"y == {Chain(depth)}"));
    Assert.Equal(Outcome.Proved, Assert.Single(proved.Obligations).Outcome);
    var failed = await Verify(program.Replace("{0}", $"y == {Chain(depth + 1)}"));
    Assert.Equal(Outcome.Failed, Assert.Single(failed.Obligations).Outcome);
  }

  [Fact]
  public async Task AnUnexpressedValueLeavesItsTargetArbitrary() {
    const string program = """
      function {:bvbuiltin "sbv_to_int"} Signed(x: bv8): int;
      procedure Q(r: bv8);
      implementation Q(r: bv8) {
        var y: int;
        assume r == 1bv8;
        y := 0;
        y := Signed(r);
        assert y == 0;
      }
      """;
    Assert.Contains("reinit V.y", Lowered(program));
    await Agree(program, VerificationOutcome.Failed);
  }

  /// <summary>
  /// A multi-term trigger stays one pattern. The instance needs both terms: with only one present, neither
  /// native Boogie nor B3 proves the check; with both, both do. Split into two patterns, the first check
  /// would verify.
  /// </summary>
  [Fact]
  public async Task AMultiTermTriggerStaysOnePattern() {
    const string program = "function f(x: int): bool; function g(x: int): bool; function h(x: int): bool;\n" +
                           "axiom (forall x: int :: {f(x), g(x)} h(x));\n" +
                           "procedure Q(); implementation Q() { assert {0}; }";
    Assert.Contains("pattern F.f(G.q0), F.g(G.q0)", Lowered(program.Replace("{0}", "f(1) && g(1) ==> h(1)")));
    // As in Boogie's pruning, the axiom is relevant only once every symbol of its trigger is in use.
    Assert.DoesNotContain("axiom", Lowered(program.Replace("{0}", "f(1) ==> h(1)")));
    await Agree(program.Replace("{0}", "f(1) ==> h(1)"), VerificationOutcome.Failed);
    await Agree(program.Replace("{0}", "f(1) && g(1) ==> h(1)"), VerificationOutcome.Verified);
  }

  /// <summary>
  /// An axiom in the definition (<c>uses</c>) of a function in use is relevant, whatever its triggers; a triggered
  /// axiom outside one, nested triggers included, is relevant only once every symbol of one of its triggers is in use.
  /// </summary>
  [Fact]
  public void RelevanceFollowsBoogiesPruning() {
    const string program = "function G(x: int): int; function H(x: int): int;\n" +
                           "function F(x: int): int uses { axiom (forall x: int :: {G(x)} G(x) == F(x)); }\n" +
                           "axiom (forall x: int :: {H(x)} H(x) == F(x));\n" +
                           "function K(x: int): int; axiom F(0) == 7 && (forall x: int :: {K(x)} K(x) == F(x));\n" +
                           "procedure Q(); implementation Q() { assert F(1) == F(1); }";
    var lowered = Lowered(program);
    Assert.Contains("pattern F.G(G.q0)", lowered);
    Assert.DoesNotContain("F.H", lowered);
    // The triggers of a nested quantifier count too.
    Assert.DoesNotContain("F.K", lowered);
  }

  /// <summary>Every assumption that cannot be lowered is recorded with its place and the reason.</summary>
  [Fact]
  public async Task LostAssumptionsAreRecorded() {
    const string program = "var m: [int]string; function f(x: int): int; function g(x: int): [int]string;\n" +
                           "axiom (forall x: int :: {f(x)} f(x) == 0 || g(x)[x] == \"\");\n" +
                           "procedure Q(x: int); requires m[x] == \"\";\nimplementation Q(x: int) { assume f(x) == 0; assert f(x) == 0; }";
    var losses = Lowering(program).Losses;
    Assert.Contains(losses, loss => loss.StartsWith("an axiom at input.bpl(2,") && loss.Contains("the map type [int]string"));
    Assert.Contains(losses, loss => loss.StartsWith("an assumption at input.bpl(3,") && loss.Contains("the global variable m"));
    await Agree(program, VerificationOutcome.Verified);
  }


  // M3 (https://github.com/erniecohen/dafny/issues/121): raw maps, with only the read-over-write axioms.

  /// <summary>
  /// The map sorts are those of the encoding Dafny pins, <c>/typeEncoding:a</c>, whose maps have the two
  /// read-over-write laws and no extensionality. Were that to change, so must the lowering of maps.
  /// </summary>
  [Fact]
  public void ThePinnedTypeEncodingIsArguments() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(Bpl.CoreOptions.TypeEncoding.Arguments, options.TypeEncodingMethod);
  }

  /// <summary>
  /// The controls below compare with native Boogie under the arguments encoding. Native Boogie uses it only for a
  /// polymorphic program (it switches a monomorphic one to SMT arrays, see
  /// <see cref="AMonomorphicProgramIsNativelyExtensional"/>), so each declares one polymorphic function, as every
  /// program Dafny produces does.
  /// </summary>
  private const string Maps =
    "type Ref; type Fld; function Poly<T>(x: T): T;\n" +
    "procedure Q(m: [int]int, m2: [int]int, bm: [int]bool, n: [int, bool]int, h: [Ref][Fld]int,\n" +
    "  i: int, j: int, v: int, b: bool, o: Ref, p: Ref, f: Fld, g: Fld);\n" +
    "implementation Q(m: [int]int, m2: [int]int, bm: [int]bool, n: [int, bool]int, h: [Ref][Fld]int,\n" +
    "  i: int, j: int, v: int, b: bool, o: Ref, p: Ref, f: Fld, g: Fld) { {0} }";

  /// <summary>Positive controls: R0, R1 in each coordinate, nested heap-like updates, and both laws universally.</summary>
  [Theory]
  [InlineData("assert m[i := v][i] == v;")]
  [InlineData("assert bm[i := true][i] && !bm[i := false][i];")]
  [InlineData("assume i != j; assert m[i := v][j] == m[j];")]
  [InlineData("assume i != j; assert n[i, b := v][j, b] == n[j, b];")]
  [InlineData("assert n[i, true := v][i, false] == n[i, false];")]
  [InlineData("assert n[i, b := v][i, b] == v;")]
  [InlineData("assert h[o := h[o][f := v]][o][f] == v;")]
  [InlineData("assume o != p; assert h[o := h[o][f := v]][p][g] == h[p][g];")]
  [InlineData("assume f != g; assert h[o := h[o][f := v]][o][g] == h[o][g];")]
  [InlineData("assert (forall a: [int]int, x: int, w: int :: a[x := w][x] == w);")]
  [InlineData("assert (forall a: [int]int, x: int, y: int, w: int :: x != y ==> a[x := w][y] == a[y]);")]
  [InlineData("assert m[i := v] == m[i := v];")]
  public async Task TheReadOverWriteLawsHold(string body) =>
    await Agree(Maps.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: a wrong value, a wrong index, the coordinate that does not differ, and extensionality,
  /// which the pinned encoding does not have; and a vacuity control, with both laws triggered.
  /// </summary>
  [Theory]
  [InlineData("assert m[i := v][i] == v + 1;")]
  [InlineData("assert m[i := v][j] == v;")]
  [InlineData("assert m[i := v][j] == m[j];")]
  [InlineData("assert n[i, true := v][j, true] == n[j, true];")]
  [InlineData("assert n[i, b := v][i, b] == n[i, b];")]
  [InlineData("assume f != g; assert h[o := h[o][f := v]][p][f] == h[p][f];")]
  [InlineData("assume (forall x: int :: m[x] == m2[x]); assert m == m2;")]
  [InlineData("assert m[i := m[i]] == m;")]
  [InlineData("assume i != j; assume m[i := v][j] == m[j] && m[i := v][i] == v; assert false;")]
  public async Task NothingBeyondTheReadOverWriteLawsHolds(string body) =>
    await Agree(Maps.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// Native Boogie verifies a monomorphic program with extensional SMT arrays, whatever the type encoding asked
  /// for. No program from Dafny is monomorphic, and the lowering follows the arguments encoding throughout, so
  /// there it is weaker than native Boogie, never stronger.
  /// </summary>
  [Fact]
  public async Task AMonomorphicProgramIsNativelyExtensional() {
    var program = Maps.Replace(" function Poly<T>(x: T): T;", "")
      .Replace("{0}", "assume (forall x: int :: m[x] == m2[x]); assert m == m2;");
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program)).Outcome);
  }

  /// <summary>One sort per signature, the result included, each with its own select and store.</summary>
  [Fact]
  public void EachSignatureIsASortOfItsOwn() {
    var lowered = Lowered(Maps.Replace("{0}", "assert m[i] == m[i] && bm[i] == bm[i] && n[i, b] == n[i, b];"));
    var sorts = lowered.Split('\n').Where(line => line.StartsWith("type G.map")).ToList();
    // [int]int, [int]bool, [int, bool]int, [Fld]int and [Ref][Fld]int.
    Assert.Equal(5, sorts.Distinct().Count());
    Assert.Equal(5, sorts.Count);
    // R0 and one R1 per index coordinate, and nothing else: 2 + 2 + 3 + 2 + 2.
    Assert.Equal(11, lowered.Split('\n').Count(line => line.StartsWith("axiom")));
  }

  /// <summary>A polymorphic map type is not modeled, and says so.</summary>
  [Fact]
  public async Task APolymorphicMapIsNotModeled() {
    const string program = "type Fld a; function H(): <a>[Fld a]a; const f: Fld int;\n" +
                           "procedure Q(); implementation Q() { assert H()[f := 1][f] == 1; }";
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("the polymorphic map type", obligation.Reason);
  }

  // M4 (https://github.com/erniecohen/dafny/issues/121): polymorphic functions and axioms, specialized on demand.

  /// <summary>As Dafny's prelude declares boxing, Lit and AtLayer, with a two-parameter identity besides.</summary>
  private const string Boxes =
    "type Box; type DT; type LayerType;\n" +
    "function $Box<T>(T): Box; function $Unbox<T>(Box): T;\n" +
    "axiom (forall<T> x: T :: { $Box(x) } $Unbox($Box(x)) == x);\n" +
    "function {:identity} Lit<T>(x: T): T { x }\n" +
    "axiom (forall<T> x: T :: { $Box(Lit(x)) } $Box(Lit(x)) == Lit($Box(x)));\n" +
    "function AtLayer<A>([LayerType]A, LayerType): A;\n" +
    "axiom (forall<A> f: [LayerType]A, ly: LayerType :: { AtLayer(f, ly) } AtLayer(f, ly) == f[ly]);\n" +
    "function {:identity} Conv<T, U>(x: T): U;\naxiom (forall<T> x: T :: (Conv(x): T) == x);\n" +
    "procedure Q(i: int, b: bool, d: DT, d2: DT, x: Box, m: [LayerType]int, mb: [LayerType]Box, l: LayerType);\n" +
    "implementation Q(i: int, b: bool, d: DT, d2: DT, x: Box, m: [LayerType]int, mb: [LayerType]Box, l: LayerType) { {0} }";

  /// <summary>
  /// Positive controls: unboxing a box gives back the value at int, bool and a datatype, Lit passes through
  /// Box, AtLayer reads a map sort at its instance, and boxing is injective at a type.
  /// </summary>
  [Theory]
  [InlineData("assert ($Unbox($Box(i)): int) == i;")]
  [InlineData("assert ($Unbox($Box(b)): bool) == b;")]
  [InlineData("assert ($Unbox($Box(d)): DT) == d;")]
  [InlineData("assert ($Unbox($Box(Lit(i))): int) == i;")]
  [InlineData("assert $Box(Lit(i)) == Lit($Box(i));")]
  [InlineData("assert AtLayer(mb, l) == mb[l];")]
  [InlineData("assume $Box(d) == $Box(d2); assert d == d2;")]
  [InlineData("assert (Conv(i): int) == i;")]
  public async Task EachInstanceHasItsLaws(string body) =>
    await Agree(Boxes.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: the reverse law, which no box has, at int and at a nominal type (at int the cast normal
  /// form hides it); boxes of different types are neither equal nor
  /// distinct; a wrong value; an identity at an instance whose types differ is not the identity; and a vacuity
  /// control with the laws instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert $Box(($Unbox(x): int)) == x;")]
  [InlineData("assert $Box(($Unbox(x): DT)) == x;")]
  [InlineData("assert $Box(i) == $Box(b);")]
  [InlineData("assert $Box(i) != $Box(b);")]
  [InlineData("assert ($Unbox($Box(i)): int) == i + 1;")]
  [InlineData("assert (Conv(i): bool);")]
  [InlineData("assume $Box(d) == x && ($Unbox($Box(i)): int) == i && AtLayer(mb, l) == mb[l]; assert false;")]
  public async Task NothingBeyondTheInstancesHolds(string body) =>
    await Agree(Boxes.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>Each instance is a function of its own, named by the function and the sorts of its type arguments.</summary>
    [Fact]
  public void InstancesAreNamedBySort() {
    var lowered = Lowered(Boxes.Replace("{0}", "assert ($Unbox($Box(i)): int) == i && ($Unbox($Box(d)): DT) == d;"));
    // At int a value of T is in the encoding's carrier, cast from and to the program's ints.
    Assert.Contains("function I.$sBox$lint$g(G.p0: G.U): T.Box", lowered);
    Assert.Contains("function I.$sBox$lT$pDT$g(G.p0: T.DT): T.Box", lowered);
    Assert.Contains("function I.$sUnbox$lint$g(G.p0: T.Box): G.U", lowered);
    Assert.Contains("G.U2int(I.$sUnbox$lint$g(I.$sBox$lint$g(G.int2U(V.i))))", lowered);
    Assert.Contains("(G.U2int(G.int2U(G.q0)) == G.q0)", lowered);
    Assert.DoesNotContain("G.int2U(G.U2int(", lowered);
    Assert.DoesNotContain("I.$sBox$lbool$g", lowered);
  }

  /// <summary>
  /// An axiom over types whose instances keep producing deeper types is not truncated: the obligation is
  /// unsupported, with the bound it passed. Native Boogie proves it.
  /// </summary>
  [Fact]
  public async Task ExpansiveSpecializationIsUnsupported() {
    const string program = "type DT; function F<T>(x: T): bool; function Poly<T>(x: T): T;\n" +
                           "axiom (forall<T> x: T, m: [int]T :: F(x) ==> F(m));\n" +
                           "procedure Q(d: DT); implementation Q(d: DT) { assume F(d); assert F(d); }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(Outcome.Unsupported, obligation.Outcome);
    Assert.Contains("nested deeper than 8", obligation.Reason);
  }

  /// <summary>An axiom over types that no instance in use determines is dropped, and the loss recorded.</summary>
  [Fact]
  public void AnUndeterminedTypeVariableIsLost() {
    const string program = "function K(): int; function P<T>(x: T): bool;\n" +
                           "axiom (forall<T> x: T :: P(x) || K() >= 0);\n" +
                           "procedure Q(); implementation Q() { assert K() == K(); }";
    Assert.Contains(Lowering(program).Losses,
      loss => loss.StartsWith("an axiom over types at input.bpl(2,") && loss.Contains("no instance in use"));
  }

  // M5 (https://github.com/erniecohen/dafny/issues/121): lambdas, lifted to functions of their captures.

  private const string Lambdas =
    "function Poly<T>(x: T): T; function f(x: int): int;\n" +
    "procedure Q(x: int, z: int) returns (m: [int]int, b: [int]bool);\n" +
    "implementation Q(x: int, z: int) returns (m: [int]int, b: [int]bool) { var k: int; {0} }";

  /// <summary>
  /// Positive controls: application; a capture read after its local is reassigned; a lambda inside a quantifier
  /// and a quantifier inside a lambda; a lambda inside a lambda.
  /// </summary>
  [Theory]
  [InlineData("assert (lambda y: int :: y + x)[3] == 3 + x;")]
  [InlineData("k := x; m := (lambda y: int :: k); k := k + 1; assert m[0] == k - 1;")]
  [InlineData("assert (forall w: int :: (lambda y: int :: y + w)[1] == 1 + w);")]
  [InlineData("b := (lambda y: int :: (forall w: int :: w == y ==> f(w) == f(y))); assert b[3];")]
  [InlineData("assert (lambda y: int :: (lambda v: int :: y + v)[1])[2] == 3;")]
  [InlineData("assert (lambda y: int :: y)[1] == 1 && (lambda y: bool :: y)[true];")]
  [InlineData("m := (lambda y: int :: x); assert m == m;")]
  public async Task ALambdaIsItsBody(string body) =>
    await Agree(Lambdas.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: equal bodies over different captures are not equal maps; a wrong value; a capture is not
  /// another variable; and a vacuity control with the lambda's axiom instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert (lambda y: int :: x) == (lambda y: int :: z);")]
  [InlineData("assert (lambda y: int :: y + x)[3] == 3;")]
  [InlineData("m := (lambda y: int :: x); assert m[0] == z;")]
  [InlineData("m := (lambda y: int :: x); assume m[0] == x; assert false;")]
  public async Task NothingBeyondTheBodyHolds(string body) =>
    await Agree(Lambdas.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// Where B3 does not share templates (free-variable lifting, see FreeVariableLiftingDoesNotUseMaximalHoleIdentity),
  /// each occurrence is a function of its own, over its captures, with the axiom triggered on its application.
  /// </summary>
  [Fact]
  public void EachOccurrenceIsLiftedOverItsCaptures() {
    var lowered = Lowered(Lambdas.Replace("{0}", "m := (lambda y: int :: x + z); m := (lambda y: int :: x + z); assert m[0] == x + z;"),
      shareLambdaTemplates: false);
    Assert.Contains("function G.lambda0(G.p0: int, G.p1: int): G.map0", lowered);
    Assert.Contains("function G.lambda1(G.p0: int, G.p1: int): G.map0", lowered);
    Assert.Contains("pattern G.select0(G.lambda0(G.q0, G.q1), G.q2) (G.select0(G.lambda0(G.q0, G.q1), G.q2) == (G.q0 + G.q1))", lowered);
    Assert.Contains("V.m := G.lambda0(V.x, V.z)", lowered);
  }

  /// <summary>
  /// Native Boogie merges alpha-equivalent lambdas, so it proves them equal, and so does B3 (P5 M5). Under
  /// free-variable lifting, B3 lifts each occurrence on its own and is the weaker of the two.
  /// </summary>
  [Fact]
  public async Task AlphaEquivalentLambdasAreMerged() {
    var program = Lambdas.Replace("{0}", "assert (lambda y: int :: y) == (lambda y: int :: y);");
    await Agree(program, VerificationOutcome.Verified);
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program, freeVarLambdaLifting: true)).Outcome);
  }

  // P5 M5 (https://github.com/erniecohen/dafny/issues/122): every lambda B3 lifts in a monomorphic context shares
  // the pinned Boogie's maximal-hole template, not only unary predicates: any number of bound variables, any
  // result type, quantifiers, lets and lambdas inside the body, and old around a bound variable.

  // One polymorphic function, as in every program Dafny produces: native Boogie switches a monomorphic program to
  // extensional SMT arrays (AMonomorphicProgramIsNativelyExtensional), and then proves lambdas equal pointwise.
  private const string Templates =
    "var g: int; function Poly<T>(x: T): T; function f(x: int): int; function h(x: int): int;\n" +
    "procedure Q(x: int, z: int) returns (m: [int]int, b: [int]bool, n: [int,int]int, p: [int,int]bool); modifies g;\n" +
    "implementation Q(x: int, z: int) returns (m: [int]int, b: [int]bool, n: [int,int]int, p: [int,int]bool) { var k: int; {0} }";

  /// <summary>
  /// Positive controls, each compared with native Boogie: alpha-equivalent lambdas outside the unary predicate
  /// fragment are equal maps, and holes with equal values make equal maps.
  /// </summary>
  [Theory]
  [InlineData("assert (lambda y: int, w: int :: y - w + x) == (lambda a: int, c: int :: a - c + x);")]
  [InlineData("assume x == z; assert (lambda y: int, w: int :: f(y) + w * x) == (lambda a: int, c: int :: f(a) + c * z);")]
  [InlineData("assert (lambda y: int :: (exists w: int :: w < y && f(w) == x)) == (lambda v: int :: (exists u: int :: u < v && f(u) == x));")]
  [InlineData("assert (lambda y: int :: (forall w: int :: {f(w)} f(w) > y + x)) == (lambda v: int :: (forall u: int :: {f(u)} f(u) > v + x));")]
  [InlineData("assert (lambda y: int :: (var t := y + x; t * t)) == (lambda v: int :: (var s := v + x; s * s));")]
  [InlineData("assert (lambda y: int :: (lambda v: int :: v + x)[y]) == (lambda u: int :: (lambda w: int :: w + x)[u]);")]
  [InlineData("assert (lambda y: int :: (lambda v: int :: y + v)[x]) == (lambda u: int :: (lambda w: int :: u + w)[x]);")]
  [InlineData("assert (lambda y: int :: old(g + y)) == (lambda v: int :: old(g) + v);")]
  [InlineData("g := g + 1; assert (lambda y: int :: old(g) + y)[0] == g - 1;")]
  [InlineData("g := g + 1; assert (lambda y: int :: old(g + f(y)))[0] == g - 1 + f(0);")]
  [InlineData("b := (lambda y: int :: (exists w: int :: f(w) == y + x)); assume b[3]; assert (lambda v: int :: (exists u: int :: f(u) == v + x))[3];")]
  public async Task AlphaEquivalentTemplatesAreShared(string body) =>
    await Agree(Templates.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls, each compared with native Boogie: templates that differ in the order of the bound
  /// variables or of an operator's arguments (equal maps, which neither proves without extensionality), a quantifier's kind, a quantifier's trigger, a nested bound variable's position, a let, or a lambda
  /// inside, are different maps; equal templates over different holes are different maps; a hole under old is the
  /// old value; and a vacuity control with a shared template's axiom instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert (lambda y: int, w: int :: y - w) == (lambda y: int, w: int :: w - y);")]
  [InlineData("assert (lambda y: int :: y + x) == (lambda y: int :: x + y);")]
  [InlineData("assert (lambda y: int :: (exists w: int :: f(w) == y)) == (lambda y: int :: (forall w: int :: f(w) == y));")]
  [InlineData("assert (lambda y: int :: (forall w: int :: {f(w)} f(w) > y)) == (lambda y: int :: (forall w: int :: f(w) > y));")]
  [InlineData("assert (lambda y: int :: (forall w: int :: {f(w)} f(w) > y)) == (lambda y: int :: (forall w: int :: {h(w)} f(w) > y));")]
  [InlineData("assert (lambda y: int :: (exists w: int :: f(w) == y)) == (lambda y: int :: (exists w: int :: f(y) == w));")]
  [InlineData("assert (lambda y: int :: (var t := y; t + x)) == (lambda y: int :: (var t := x; t + y));")]
  [InlineData("assert (lambda y: int :: (var t := y; t + x)) == (lambda y: int :: (var t := y * y; t + x));")]
  [InlineData("assert (lambda y: int :: (lambda v: int :: y + v)[x]) == (lambda u: int :: (lambda w: int :: u - w)[x]);")]
  [InlineData("assert (lambda y: int, w: int :: y + w + x) == (lambda a: int, c: int :: a + c + z);")]
  [InlineData("g := g + 1; assert (lambda y: int :: old(g) + y) == (lambda y: int :: g + y);")]
  [InlineData("g := g + 1; assert (lambda y: int :: old(g + y)) == (lambda y: int :: g + y);")]
  [InlineData("b := (lambda y: int :: (exists w: int :: f(w) == y + x)); assume b == (lambda v: int :: (exists u: int :: f(u) == v + x)) && b[0]; assert false;")]
  [InlineData("n := (lambda y: int, w: int :: y * w + x); assume n == (lambda a: int, c: int :: a * c + x); assert n[2, 3] == 6;")]
  public async Task DifferentTemplatesOrHolesAreNotShared(string body) =>
    await Agree(Templates.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// Structure: alpha-equivalent occurrences are one function, over their maximal holes, each applied to its own
  /// hole values; a nested binder stays in the template and a hole under a dropped old reads the old state.
  /// </summary>
  [Fact]
  public void AlphaEquivalentOccurrencesAreOneFunctionOverTheirHoles() {
    var lowered = Lowered(Templates.Replace("{0}",
      "p := (lambda y: int, w: int :: (exists u: int :: f(u) == y + w * x)); p := (lambda a: int, c: int :: (exists v: int :: f(v) == a + c * z)); assert true;"));
    Assert.Contains("function G.lambda0(G.p0: int): G.map", lowered);
    Assert.DoesNotContain("function G.lambda1(", lowered);
    Assert.Contains("V.p := G.lambda0(V.x)", lowered);
    Assert.Contains("V.p := G.lambda0(V.z)", lowered);
    var old = Lowered(Templates.Replace("{0}", "m := (lambda y: int :: old(g + y)); assert true;"));
    Assert.Contains("V.m := G.lambda0(O.g)", old);
  }

  /// <summary>
  /// A binder with attributes inside the template: Boogie compares attributes by QKeyValue.Equals, which compares
  /// their parameter lists by reference, so it never shares two such occurrences, and B3 keeps each occurrence's
  /// own function. Negative controls for a quantifier and a let, compared with native Boogie, and structure;
  /// without the attribute both share.
  /// </summary>
  [Theory]
  [InlineData("assert (lambda y: int :: (forall w: int :: {:qid \"a\"} f(w) > y + x)) == " +
              "(lambda y: int :: (forall w: int :: {:qid \"a\"} f(w) > y + x));", "{:qid \"a\"} ")]
  [InlineData("assert (lambda y: int :: (var t := y + x; {:weight 3} t * t)) == " +
              "(lambda y: int :: (var t := y + x; {:weight 3} t * t));", "{:weight 3} ")]
  public async Task AnAttributedBinderInsideKeepsTheOccurrenceFunction(string equal, string attribute) {
    await Agree(Templates.Replace("{0}", equal), VerificationOutcome.Failed);
    await Agree(Templates.Replace("{0}", equal.Replace(attribute, "")), VerificationOutcome.Verified);
    var lowered = Lowered(Templates.Replace("{0}",
      "b := (lambda y: int :: (forall w: int :: {:weight 3} f(w) > y + x)); b := (lambda y: int :: (forall w: int :: {:weight 3} f(w) > y + x)); assert true;"));
    Assert.Contains("function G.lambda1(", lowered);
  }

  [Theory]
  [InlineData("assert (lambda y: int :: y < x + z) == (lambda v: int :: v < z + x);", VerificationOutcome.Verified)]
  [InlineData("assume z == x + 2; assert (lambda y: int :: x < y && y < z)[x + 1];", VerificationOutcome.Verified)]
  [InlineData("assert (lambda y: int :: y < x) == (lambda v: int :: v < z);", VerificationOutcome.Failed)]
  [InlineData("assert (lambda y: int :: y < x) == (lambda v: int :: v >= x);", VerificationOutcome.Failed)]
  [InlineData("assume x == 2 && z == 3; b := (lambda y: int :: y < x + z); assume b[4] && b == (lambda v: int :: v < z + x); assert false;", VerificationOutcome.Failed)]
  public async Task PredicateLambdaTemplatesKeepTheirOwnArguments(string body, VerificationOutcome expected) =>
    await Agree(Lambdas.Replace("{0}", body), expected);

  [Fact]
  public async Task FreeVariableLiftingDoesNotUseMaximalHoleIdentity() {
    var program = Lambdas.Replace("{0}", "assert (lambda y: int :: y < x + z) == (lambda v: int :: v < z + x);");
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program, freeVarLambdaLifting: true)).Outcome);
  }

  /// <summary>
  /// Review counterexample (https://github.com/erniecohen/dafny/pull/714): one lambda occurrence inside an axiom
  /// over types, instantiated at two types, is two functions, each with the body at its own types.
  /// </summary>
  [Fact]
  public async Task ALambdaInAnAxiomOverTypesIsLiftedPerInstance() {
    // Over two nominal types: at int and bool the program's P(Def(): int) is cast through the carrier, which the
    // lambda's body is not, so there neither native Boogie nor B3 relates the two.
    const string program = "type A; type B; function Def<T>(): T; function P<T>(x: T): bool; function H<T>(x: T): [int]bool;\n" +
                           "axiom (forall<T> x: T :: H(x) == (lambda i: int :: P(Def(): T)));\n" +
                           "procedure p(a: A, b: B); implementation p(a: A, b: B) {\n" +
                           "  var c: [int]bool; c := H(a); assume P(Def(): A); assume !P(Def(): B); assert H(b)[0]; }";
    await Agree(program, VerificationOutcome.Failed);
    // Its control: at the type whose P holds, the lambda's value follows.
    await Agree(program.Replace("assert H(b)[0]", "assert H(a)[0]"), VerificationOutcome.Verified);
  }


  /// <summary>Without global variables, <c>old</c> inside a lambda changes nothing, as elsewhere.</summary>
  [Fact]
  public async Task OldInsideALambdaWithoutGlobalsIsTheIdentity() =>
    await Agree(Lambdas.Replace("{0}", "assert (lambda y: int :: old(x) + y)[0] == x;"), VerificationOutcome.Verified);

  // P5 M2 (https://github.com/erniecohen/dafny/issues/122): lambdas that read the state. The pinned Boogie lifts a
  // lambda before verification (ExecutionEngine.PreProcessProgramVerification calls LambdaHelper.ExpandLambdas), by
  // LiftLambdaMaxHoles, which Dafny uses: a global g read inside old in the body becomes old(g), and every maximal
  // subexpression free of the lambda's bound variables, a global read in the current state and old(g) included,
  // becomes an argument of the lifted function, evaluated where the lambda is. So a lambda's value reads the
  // globals in the state where it is evaluated, and old reads the old state there: on entry in the body and the
  // implementation's ensures, before the call in a callee's ensures.

  private const string LambdaState =
    "var g: int; var h: int;\n" +
    "procedure P(); modifies g; ensures g == old(g) + 1;\n" +
    "procedure Rec() returns (r: [int]int); modifies g; ensures g == old(g) + 1;\n" +
    "  ensures (forall y: int :: r[y] == (lambda v: int :: old(g) + v)[y]);\n" +
    "procedure Q() returns (m: [int]int, b: [int]bool); modifies g, h; {1}\n" +
    "implementation Q() returns (m: [int]int, b: [int]bool) { var k: int; {0} }";

  private static string LambdaStateProgram(string body, string contract = "") =>
    LambdaState.Replace("{0}", body).Replace("{1}", contract);

  /// <summary>
  /// Positive controls: a lambda reads a global, and old of a global, in the state where it is evaluated, whatever
  /// is assigned or called later; both in one lambda; a lambda under old; a lambda in a lambda; a lambda in a
  /// callee's ensures reads old before the call.
  /// </summary>
  [Theory]
  [InlineData("m := (lambda y: int :: g + y); assert m[1] == g + 1;")]
  [InlineData("g := 5; m := (lambda y: int :: g + y); g := 7; assert m[1] == 6;")]
  [InlineData("g := 5; m := (lambda y: int :: g); call P(); assert m[0] == 5 && g == 6;")]
  [InlineData("m := (lambda y: int :: old(g) + y); g := g + 1; assert m[0] == g - 1;")]
  [InlineData("g := 3; m := (lambda y: int :: old(g) - g); assert m[0] == old(g) - 3;")]
  [InlineData("g := g + 1; m := old((lambda y: int :: g + y)); assert m[0] == g - 1;")]
  [InlineData("g := 2; m := (lambda y: int :: (lambda v: int :: g + old(g) + v)[y]); assert m[1] == 3 + old(g);")]
  [InlineData("g := 4; call m := Rec(); assert m[1] == 5 && g == 5;")]
  [InlineData("h := 1; b := (lambda y: int :: old(h) == h - 1 && g == g); assert b[0] <==> old(h) == 0;")]
  public async Task ALambdaReadsTheStateWhereItIsEvaluated(string body) =>
    await Agree(LambdaStateProgram(body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: a lambda does not follow a later assignment or call, does not read old as the current
  /// state nor a callee's old as the state after the call or on entry; two lambdas over different globals are not
  /// equal; and a vacuity control with the axiom instantiated over both states.
  /// </summary>
  [Theory]
  [InlineData("g := 5; m := (lambda y: int :: g); g := 7; assert m[0] == 7;")]
  [InlineData("m := (lambda y: int :: old(g)); g := g + 1; assert m[0] == g;")]
  [InlineData("m := (lambda y: int :: g); call P(); assert m[0] == g;")]
  [InlineData("g := g + 1; m := old((lambda y: int :: g + y)); assert m[0] == g;")]
  [InlineData("g := 4; call m := Rec(); assert m[1] == 6;")]
  [InlineData("g := 4; call m := Rec(); assert m[1] == old(g) + 1;")]
  [InlineData("assert (lambda y: int :: g) == (lambda y: int :: h);")]
  [InlineData("m := (lambda y: int :: g + old(g)); assume m[0] == g + old(g); assert false;")]
  public async Task ALambdaKnowsNothingElseAboutTheState(string body) =>
    await Agree(LambdaStateProgram(body), VerificationOutcome.Failed);

  /// <summary>A lambda in the implementation's own ensures reads old as the entry state, at every return.</summary>
  [Theory]
  [InlineData("g := g + 1;", VerificationOutcome.Verified)]
  [InlineData("g := g + 2;", VerificationOutcome.Failed)]
  [InlineData("call P();", VerificationOutcome.Verified)]
  [InlineData("call P(); if (*) { return; } call P();", VerificationOutcome.Failed)]
  public async Task ALambdaInAnEnsuresReadsTheEntryState(string body, VerificationOutcome expected) =>
    await Agree(LambdaStateProgram(body, "ensures (lambda y: int :: g - old(g))[0] == 1;"), expected);

  /// <summary>
  /// The lifted function takes the current and the old value of a global as two captures, and the lambda's value
  /// passes the entry value for the old one.
  /// </summary>
  [Fact]
  public void AGlobalIsCapturedInEachStateItIsReadIn() {
    var lowered = Lowered(LambdaStateProgram("m := (lambda y: int :: old(g) - g + y); assert m[0] == 0;"), shareLambdaTemplates: false);
    Assert.Contains("function G.lambda0(G.p0: int, G.p1: int): G.map0", lowered);
    Assert.Contains("(G.select0(G.lambda0(G.q0, G.q1), G.q2) == ((G.q0 - G.q1) + G.q2))", lowered);
    Assert.Contains("V.m := G.lambda0(O.g, S.g)", lowered);
  }

  /// <summary>
  /// Review counterexamples (https://github.com/erniecohen/dafny/pull/713): the arguments encoding has no reverse
  /// cast <c>Int2U(U2Int(u)) == u</c>, so an instance at int or bool must not route a value of a type variable
  /// through int or bool, nor let a quantifier over a type variable range over the cast's image only.
  /// </summary>
  [Theory]
  [InlineData("function g<T>(x: T): T; function Q<T>(x: T): bool;\naxiom (forall<T> x: T :: Q(g(x)));\n" +
              "axiom (forall i: int :: !Q(i));\nprocedure p(); implementation p() { var b: bool; b := Q(0); assert false; }")]
  [InlineData("function g<T>(x: T): T; function Q<T>(x: T): bool;\naxiom (forall<T> x: T :: Q(g(x)));\n" +
              "axiom (forall i: bool :: !Q(i));\nprocedure p(); implementation p() { var b: bool; b := Q(true); assert false; }")]
  [InlineData("type Box; function B<T>(x: T): Box; function F(b: Box): bool;\n" +
              "axiom (forall<T> b: Box :: F(b) ==> (exists x: T :: B(x) == b));\n" +
              "procedure p(b1: Box, b2: Box, b3: Box); implementation p(b1: Box, b2: Box, b3: Box) {\n" +
              "  var c: bool; c := B(true) == b1; assume F(b1) && F(b2) && F(b3); assert b1 == b2 || b1 == b3 || b2 == b3; }")]
  [InlineData("function g<T>(x: T): T; function Q<T>(x: T): bool;\naxiom (forall<T> x: T :: Q(g(x)));\n" +
              "axiom (forall i: int :: !Q(i));\nprocedure p(); implementation p() { var b: bool; var c: int; c := g(0); b := Q(0); assert false; }")]
  public async Task AnInstanceAtIntOrBoolHasNoReverseCast(string program) =>
    await Agree(program, VerificationOutcome.Failed);

  // P7 M3 (https://github.com/erniecohen/dafny/issues/124): the carrier casts at real and positive-width bitvectors.

  /// <summary>
  /// As <see cref="Boxes"/>, over reals and bitvectors of two widths, with a generic identity that has a body and a
  /// map of reals passed whole at a type variable.
  /// </summary>
  private const string RealAndWordBoxes =
    "type Box; type LayerType;\n" +
    "function $Box<T>(T): Box; function $Unbox<T>(Box): T;\n" +
    "axiom (forall<T> x: T :: { $Box(x) } $Unbox($Box(x)) == x);\n" +
    "function {:identity} Lit<T>(x: T): T { x }\n" +
    "axiom (forall<T> x: T :: { $Box(Lit(x)) } $Box(Lit(x)) == Lit($Box(x)));\n" +
    "function Id<T>(x: T): T { x }\n" +
    "function AtLayer<A>([LayerType]A, LayerType): A;\n" +
    "axiom (forall<A> f: [LayerType]A, ly: LayerType :: { AtLayer(f, ly) } AtLayer(f, ly) == f[ly]);\n" +
    "procedure Q(i: int, r: real, r2: real, w: bv8, w2: bv8, v: bv16, x: Box, mr: [int]real, mw: [LayerType]bv8, l: LayerType);\n" +
    "implementation Q(i: int, r: real, r2: real, w: bv8, w2: bv8, v: bv16, x: Box, mr: [int]real, mw: [LayerType]bv8, l: LayerType) { {0} }";

  /// <summary>
  /// Positive controls: unboxing gives back a real and a bitvector of each width; Lit passes through Box; boxing is
  /// injective at real and at bv8; a generic body at real and bv8; native operators on what comes out of the
  /// carrier; a map of reals boxed whole.
  /// </summary>
  [Theory]
  [InlineData("assert ($Unbox($Box(r)): real) == r;")]
  [InlineData("assert ($Unbox($Box(w)): bv8) == w && ($Unbox($Box(v)): bv16) == v;")]
  [InlineData("assert ($Unbox($Box(Lit(r))): real) == r && ($Unbox($Box(Lit(w))): bv8) == w;")]
  [InlineData("assert $Box(Lit(r)) == Lit($Box(r)) && $Box(Lit(w)) == Lit($Box(w));")]
  [InlineData("assume $Box(r) == $Box(r2); assert r == r2;")]
  [InlineData("assume $Box(w) == $Box(w2); assert w == w2;")]
  [InlineData("assert Id(r) == r && Id(w) == w && Id(Id(v)) == v;")]
  [InlineData("assume r == 1.5 && w == 255bv8; assert Id(r) * 2.0 == 3.0 && Id(w)[4:0] == 15bv4;")]
  [InlineData("assert ($Unbox($Box(Id(r))): real) == Id(r);")]
  [InlineData("assert ($Unbox($Box(mr)): [int]real) == mr && ($Unbox($Box(mr)): [int]real)[i] == mr[i];")]
  [InlineData("assert ($Unbox($Box(r)): real) == r && ($Unbox($Box(i)): int) == i && ($Unbox($Box(w)): bv8) == w;")]
  public async Task CarrierCastsAtRealAndBitVectors(string body) =>
    await Agree(RealAndWordBoxes.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: the reverse law, at real and at bv8; boxes of a real and of an int, of a real and of a
  /// bitvector, and of two bitvector widths are neither equal nor distinct, since all share the carrier; a wrong
  /// value through a type variable; and a vacuity control with the laws and both casts instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert $Box(($Unbox(x): real)) == x;")]
  [InlineData("assert $Box(($Unbox(x): bv8)) == x;")]
  [InlineData("assert $Box(r) == $Box(i);")]
  [InlineData("assert $Box(r) != $Box(i);")]
  [InlineData("assert $Box(r) == $Box(w);")]
  [InlineData("assert $Box(r) != $Box(w);")]
  [InlineData("assert $Box(w) != $Box(v);")]
  [InlineData("assert ($Unbox($Box(r)): real) == r + 1.0;")]
  [InlineData("assume w == 1bv8; assert Id(w) == 2bv8;")]
  [InlineData("assume r != r2; assert $Box(r) == $Box(r2);")]
  [InlineData("assume ($Unbox($Box(r)): real) == r && ($Unbox($Box(w)): bv8) == w && Id(v) == v && $Box(mr) == x; assert false;")]
  public async Task NothingBeyondTheCarrierCastsAtRealAndBitVectorsHolds(string body) =>
    await Agree(RealAndWordBoxes.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// The review counterexamples of <see cref="AnInstanceAtIntOrBoolHasNoReverseCast"/>, at real and at bv8: a value
  /// of a type variable is never routed through the native sort, and a quantifier over a type variable ranges over
  /// the whole carrier.
  /// </summary>
  [Theory]
  [InlineData("real", "0.5")]
  [InlineData("bv8", "1bv8")]
  [InlineData("bv16", "1bv16")]
  public async Task AnInstanceAtRealOrABitVectorHasNoReverseCast(string sort, string literal) {
    const string prelude = "function g<T>(x: T): T; function Q<T>(x: T): bool;\naxiom (forall<T> x: T :: Q(g(x)));\n";
    await Agree(prelude + $"axiom (forall i: {sort} :: !Q(i));\nprocedure p(); implementation p() {{ var b: bool; b := Q({literal}); assert false; }}",
      VerificationOutcome.Failed);
    await Agree(prelude + $"axiom (forall i: {sort} :: !Q(i));\nprocedure p(); implementation p() {{ var b: bool; var c: {sort}; c := g({literal}); b := Q({literal}); assert false; }}",
      VerificationOutcome.Failed);
    // An existential over a type variable at the native sort does not bound the number of boxes.
    await Agree("type Box; function B<T>(x: T): Box; function F(b: Box): bool;\n" +
                "axiom (forall<T> b: Box :: F(b) ==> (exists x: T :: B(x) == b));\n" +
                "procedure p(b1: Box, b2: Box, b3: Box); implementation p(b1: Box, b2: Box, b3: Box) {\n" +
                $"  var c: bool; c := B({literal}) == b1; assume F(b1) && F(b2) && F(b3); assert b1 == b2 || b1 == b3 || b2 == b3; }}",
      VerificationOutcome.Failed);
  }

  /// <summary>
  /// The casts of each native sort are declared only where an instance uses them, each with the left-inverse law
  /// only, triggered on the cast into the carrier; a call casts its argument into the carrier and its result back.
  /// </summary>
  [Fact]
  public void CarrierCastsAreDeclaredPerSortWithTheLeftInverseOnly() {
    var lowered = Lowered(RealAndWordBoxes.Replace("{0}", "assert ($Unbox($Box(r)): real) == r && Id(w) == w;"));
    Assert.Contains("type G.U", lowered);
    Assert.Contains("function I.$sBox$lreal$g(G.p0: G.U): T.Box", lowered);
    Assert.Contains("function G.real2U(G.p0: real): G.U", lowered);
    Assert.Contains("function G.U2real(G.p0: G.U): real", lowered);
    Assert.Contains("function G.bv8_2U(G.p0: @bv8): G.U", lowered);
    Assert.Contains("function G.U2bv8(G.p0: G.U): @bv8", lowered);
    Assert.Contains("G.U2real(I.$sUnbox$lreal$g(I.$sBox$lreal$g(G.real2U(V.r))))", lowered);
    Assert.Matches(@"axiom \(forall (G\.q\d+): real pattern G\.real2U\(\1\) \(G\.U2real\(G\.real2U\(\1\)\) == \1\)\)", lowered);
    Assert.Matches(@"axiom \(forall (G\.q\d+): @bv8 pattern G\.bv8_2U\(\1\) \(G\.U2bv8\(G\.bv8_2U\(\1\)\) == \1\)\)", lowered);
    Assert.DoesNotContain("G.real2U(G.U2real(G.q", lowered);
    Assert.DoesNotContain("G.bv8_2U(G.U2bv8(G.q", lowered);
    // Each type is declared once; no sort in use is merged with another, and nothing unused is declared.
    Assert.Single(lowered.Split('\n'), line => line == "type G.U");
    Assert.DoesNotContain("G.int2U", lowered);
    Assert.DoesNotContain("G.bv16_2U", lowered);
    Assert.DoesNotContain("G.U2bv16", lowered);
  }

  // P7 M4 (https://github.com/erniecohen/dafny/issues/124): maps over a type variable at a native type, read and
  // written through the map's carrier view, as the pinned arguments encoding reads and writes every map.

  /// <summary>
  /// Generic reads, writes and constant maps (Get, Put, Const, and Dafny's AtLayer), and a generic read of a nested map
  /// (Corner), at int, bool, real and bv8 in index and result positions; maps at the ground types besides.
  /// </summary>
  private const string NativeMaps =
    "type LayerType;\n" +
    "function AtLayer<A>([LayerType]A, LayerType): A;\n" +
    "axiom (forall<A> f: [LayerType]A, ly: LayerType :: { AtLayer(f, ly) } AtLayer(f, ly) == f[ly]);\n" +
    "function Get<K, V>(m: [K]V, k: K): V { m[k] }\n" +
    "function Put<K, V>(m: [K]V, k: K, v: V): [K]V { m[k := v] }\n" +
    "function Const<K, V>(v: V): [K]V { (lambda k: K :: v) }\n" +
    "function Corner<T>(m: [int][int]T): T { m[0][0] }\n" +
    "function Probe<V>(m: [int]V, x: V): bool { m[0 := x][0] == x }\nfunction Junk<T>(): T;\n" +
    "function AllProbe<V>(m: [int]V): bool { (forall x: V :: m[0 := x][0] == x) }\n" +
    "function Upd<V>(m: [int]V, v: V): [int]V { (lambda k: int :: if k == 0 then v else m[k]) }\n" +
    "procedure Q(i: int, j: int, b: bool, r: real, r2: real, w: bv8, w2: bv8, l: LayerType, mi: [LayerType]int,\n" +
    "  mb: [int]bool, mr: [int]real, rk: [real]int, mw: [LayerType]bv8, wk: [bv8]int, nr: [int][int]real);\n" +
    "implementation Q(i: int, j: int, b: bool, r: real, r2: real, w: bv8, w2: bv8, l: LayerType, mi: [LayerType]int,\n" +
    "  mb: [int]bool, mr: [int]real, rk: [real]int, mw: [LayerType]bv8, wk: [bv8]int, nr: [int][int]real) { {0} }";

  /// <summary>
  /// Positive controls: a generic read is the ground read, a generic write is the ground write, a read over a write
  /// through either at the same and at another index, a constant map, and a nested map, at each native type.
  /// </summary>
  [Theory]
  [InlineData("assert AtLayer(mi, l) == mi[l] && AtLayer(mw, l) == mw[l];")]
  [InlineData("assert Get(mr, i) == mr[i] && Get(rk, r) == rk[r] && Get(mb, i) == mb[i] && Get(wk, w) == wk[w];")]
  [InlineData("assert Get(Put(mr, i, r), i) == r && Put(mr, i, r)[i] == r && Put(wk, w, j)[w] == j;")]
  [InlineData("assert Get(mr[i := r], i) == r && Get(mw[l := w], l) == w && Get(mb[i := b], i) == b;")]
  [InlineData("assume i != j; assert Get(Put(mr, i, r), j) == mr[j] && Put(mb, i, b)[j] == mb[j];")]
  [InlineData("assume w != w2; assert Put(wk, w, j)[w2] == wk[w2] && Get(wk[w := j], w2) == wk[w2];")]
  [InlineData("assert Put(mr, i, r) == mr[i := r] && Put(mi, l, j) == mi[l := j] && Put(rk, r, i) == rk[r := i];")]
  [InlineData("assert Corner(nr) == nr[0][0] && Corner(nr[0 := mr]) == mr[0];")]
  [InlineData("assert Probe(mr, r) && Probe(mb, b);")]
  [InlineData("assert Probe(mr, Junk());")]
  public async Task MapsAtNativeTypeVariables(string body) =>
    await Agree(NativeMaps.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// A lambda in an instance, with its map at a native type variable, is read through the carrier view. Native Boogie
  /// lifts a lambda in the body of a polymorphic function without the function's type parameters: the type in its
  /// axiom is a fresh constant, so the axiom does not apply at the instance and native proves none of these. B3
  /// lowers the lambda at the instance's types (see "Lambdas" in docs/dev/b3/backend.md), as it already did at a
  /// nominal type, and proves each; a wrong value is reported by both.
  /// </summary>
  [Theory]
  [InlineData("assert Const(r)[i] == r;")]
  [InlineData("assert Get(Const(w), i) == w && (Const(b): [real]bool)[r] == b;")]
  [InlineData("assert Upd(mr, r)[0] == r && Upd(mr, r)[1] == mr[1] && Get(Upd(mr, r), 0) == r;")]
  public async Task ALambdaAtANativeTypeVariableReadsTheCarrierView(string body) {
    var program = NativeMaps.Replace("{0}", body);
    Assert.Equal(VerificationOutcome.Failed, await Native(program));
    Assert.Equal(VerificationOutcome.Verified, (await Verify(program)).Outcome);
    await Agree(NativeMaps.Replace("{0}", body.Replace("== r", "== r2").Replace("== w", "== w2").Replace("== b", "== !b")),
      VerificationOutcome.Failed);
  }

  /// <summary>
  /// Negative controls: a wrong value, a wrong index and another index through a type-variable position; a write of the
  /// value already there is not the same map; a value of the carrier that need not be canonical, bound by a
  /// quantifier over the type variable at a native type, is not read back as written, since R0 of the view is guarded, as in the encoding, by the
  /// value being canonical; and a vacuity control with the view, both definitions and the casts of
  /// every native type instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert Get(Put(mr, i, r), i) == r2;")]
  [InlineData("assert Get(Put(mr, i, r), j) == mr[j];")]
  [InlineData("assert Put(wk, w, j)[w2] == j;")]
  [InlineData("assume w != w2; assert AtLayer(mw[l := w], l) == w2;")]
  [InlineData("assert Const(r)[i] == r2;")]
  [InlineData("assert Corner(nr) == nr[0][1];")]
  [InlineData("assert Put(mr, i, mr[i]) == mr;")]
  [InlineData("assert AllProbe(mr);")]
  [InlineData("assert AllProbe(mb);")]
  [InlineData("assume Get(Put(mr, i, r), i) == r && AtLayer(mi, l) == mi[l] && Put(mw, l, w)[l] == w && " +
              "Const(b)[i] == b && Get(rk[r := j], r) == j && Corner(nr) == nr[0][0]; assert false;")]
  public async Task NothingBeyondTheMapsAtNativeTypeVariablesHolds(string body) =>
    await Agree(NativeMaps.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// A map sort read at a native type variable has a carrier view, with its R0 guarded by the value being canonical,
  /// one R1, and the definitions of the map's own select and store by the view; a map read only at its ground types
  /// has none.
  /// </summary>
  [Fact]
  public void AMapAtANativeTypeVariableHasACarrierView() {
    var lowered = Lowered(NativeMaps.Replace("{0}", "assert Get(mr, i) == mr[i];"));
    Assert.Matches(@"function (G\.selectU\d+)\(G\.p0: (G\.map\d+), G\.p1: G\.U\): G\.U", lowered);
    var view = Regex.Match(lowered, @"function G\.selectU(\d+)\(").Groups[1].Value;
    Assert.Contains($"function G.storeU{view}(G.p0: G.map{view}, G.p1: G.U, G.p2: G.U): G.map{view}", lowered);
    // R0, guarded at the native result, and R1.
    Assert.Matches($@"\(\(G\.real2U\(G\.U2real\((G\.q\d+)\)\) == \1\) ==> \(G\.selectU{view}\(G\.storeU{view}\(", lowered);
    Assert.Matches($@"G\.q\d+ == G\.q\d+ \|\| G\.selectU{view}\(G\.storeU{view}\(", lowered);
    // The definitions of the ground select and store.
    Assert.Matches($@"\(G\.select{view}\((G\.q\d+), (G\.q\d+)\) == G\.U2real\(G\.selectU{view}\(\1, G\.int2U\(\2\)\)\)\)", lowered);
    Assert.Matches($@"== G\.storeU{view}\((G\.q\d+), G\.int2U\((G\.q\d+)\), G\.real2U\((G\.q\d+)\)\)\)\)", lowered);
    Assert.DoesNotContain("G.selectU", Lowered(NativeMaps.Replace("{0}", "assert mr[i] == mr[i];")));
  }

  // P5 (https://github.com/erniecohen/dafny/issues/122): global state, old, calls by their contracts, where clauses.
  // Each rule is the pinned Boogie's, read from its source: entry (VerificationConditionGenerator.PassifyImpl and
  // ConditionGeneration.InjectPreconditions), returns (DesugarReturns.InjectPostConditions), calls
  // (CallCmd.ComputeDesugaring), havoc and old (ConditionGeneration.TurnIntoPassiveCmd), and map assignments
  // (AssignCmd.AsSimpleAssignCmd).

  private const string State =
    "var g: int; var h: int; var w: int where w >= 0;\n" +
    "procedure P(); modifies g; ensures g == old(g) + 1;\n" +
    "procedure Keep(); ensures g == old(g);\n" +
    "procedure Havoc(); modifies g;\n" +
    "procedure Set(x: int); modifies g; ensures g == x + 1;\n" +
    "procedure Swap() returns (r: int); modifies g; ensures g == 1 && r == 2;\n" +
    "procedure Next(x: int) returns (r: int); ensures r == x + 1;\n" +
    "procedure ReadH(); modifies g; ensures g == old(h);\n" +
    "procedure W(); modifies w;\n" +
    "procedure Q(); modifies g, h, w; {1}\n" +
    "implementation Q() { var x: int; {0} }";

  private static string StateProgram(string body, string contract = "") =>
    State.Replace("{0}", body).Replace("{1}", contract);

  /// <summary>
  /// A call havocs exactly the callee's modifies, keeps every other global, and assumes the callee's ensures with
  /// <c>old</c> reading the state before the call (positive controls).
  /// </summary>
  [Theory]
  [InlineData("g := 5; call P(); assert g == 6;")]
  [InlineData("g := 5; h := 7; call Havoc(); assert h == 7;")]
  [InlineData("g := 5; call Keep(); assert g == 5;")]
  [InlineData("call P(); call P(); assert g == old(g) + 2;")]
  [InlineData("g := 5; call P(); assert old(g) + 0 == old(g) && g == 6;")]
  [InlineData("h := 3; call ReadH(); assert g == 3;")]
  [InlineData("g := 5; call Set(g); assert g == 6;")]
  [InlineData("call g := Swap(); assert g == 2;")]
  [InlineData("x := 1; call x := Next(x); assert x == 2;")]
  [InlineData("call W(); assert w >= 0;")]
  [InlineData("g, h := h, g; assert g == old(h) && h == old(g);")]
  public async Task ACallHavocsExactlyItsFrameAndAssumesItsEnsures(string body) =>
    await Agree(StateProgram(body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: a modified global is havocked, an ensures' old is the state before the call and not after
  /// it nor on entry, an output target in the frame takes the output's value, and a global's where clause is all
  /// that constrains it after a havoc; and a vacuity control, with the ensures assumed.
  /// </summary>
  [Theory]
  [InlineData("g := 5; call Havoc(); assert g == 5;")]
  [InlineData("g := 5; call P(); assert g == 5;")]
  [InlineData("g := 5; call P(); assert g == old(g) + 1;")]
  [InlineData("call P(); call P(); assert g == old(g) + 1;")]
  [InlineData("call g := Swap(); assert g == 1;")]
  [InlineData("g := 5; call Set(g); assert g == 5;")]
  [InlineData("call W(); assert w >= 1;")]
  [InlineData("h := 3; call ReadH(); assert g == old(h);")]
  [InlineData("g := 5; call P(); assume g == 6; assert false;")]
  public async Task ACallChangesNothingElseAndKnowsNothingMore(string body) =>
    await Agree(StateProgram(body), VerificationOutcome.Failed);

  /// <summary>
  /// The implementation's own postconditions read old as its entry state, also after calls whose ensures read
  /// their own old, and are checked at every normal return: an early one and the end.
  /// </summary>
  [Fact]
  public async Task PostconditionsAreCheckedAtEveryReturnWithEntryOld() {
    const string twice = "ensures g == old(g) + 2;";
    await Agree(StateProgram("call P(); call P();", twice), VerificationOutcome.Verified);
    await Agree(StateProgram("call P();", twice), VerificationOutcome.Failed);
    // Two returns: the early one satisfies the ensures, the end does not; the other way round too.
    var early = StateProgram("call P(); call P(); if (*) { return; } call P();", twice);
    await Agree(early, VerificationOutcome.Failed);
    var result = await Verify(early);
    Assert.Equal([Outcome.Proved, Outcome.Failed], result.Obligations.Select(o => o.Outcome));
    var late = StateProgram("call P(); if (*) { return; } call P();", twice);
    await Agree(late, VerificationOutcome.Failed);
    Assert.Equal([Outcome.Failed, Outcome.Proved], (await Verify(late)).Obligations.Select(o => o.Outcome));
    await Agree(StateProgram("call P(); if (*) { call P(); return; } call P();", twice), VerificationOutcome.Verified);
  }

  /// <summary>
  /// A postcondition that fails where control falls off the end is reported at the return that Boogie's structured
  /// translation synthesizes for that path, as natively: after a last loop, the loop; after a break out of a last
  /// loop, the break; after a last if without an else, the if; after an empty last if whose else is infeasible, the
  /// then branch's closing brace; and after a last simple block, the closing brace, also after a loop that is not last.
  /// </summary>
  [Theory]
  [InlineData("x := 0;\n  while (x < 3) invariant x <= 3; { x := x + 1; }", 4)]
  [InlineData("x := 0;\n  while (true) {\n    if (x >= 3) {\n      break;\n    }\n    x := x + 1;\n  }", 6)]
  [InlineData("x := 0;\n  if (x > 7) { x := 5; return; }", 4)]
  [InlineData("x := 0;\n  if (x > 7) { x := 5; return; } else { x := 1; }", 4)]
  [InlineData("x := 0;\n  if (x < 7) { }", 4)]
  [InlineData("x := 0;\n  while (x < 3) invariant x <= 3; { x := x + 1; }\n  x := x + 1;", 6)]
  [InlineData("x := 0;", 4)]
  public async Task AFallOffPostconditionIsReportedAtTheNativeReturn(string body, int line) {
    var program = "procedure Q() returns (x: int); ensures x == 5;\nimplementation Q() returns (x: int) {\n  " +
                  body + "\n}";
    var native = new ConcurrentBag<(int Line, int Column)>();
    Assert.Equal(VerificationOutcome.Failed, await Native(program, error => native.Add((error.Tok.line, error.Tok.col))));
    var failure = Assert.Single((await Verify(program)).Obligations, o => o.Outcome != Outcome.Proved);
    Assert.Equal(Outcome.Failed, failure.Outcome);
    Assert.Equal(B3ObligationKind.Postcondition, failure.Obligation.Kind);
    Assert.Equal(line, failure.Obligation.Token.line);
    Assert.Equal([(failure.Obligation.Token.line, failure.Obligation.Token.col)], native.ToArray());
    var joined = Assert.Single((await Verify(program, joinThreshold: 0)).Obligations, o => o.Outcome != Outcome.Proved);
    Assert.Equal(Outcome.Failed, joined.Outcome);
    Assert.Equal([(joined.Obligation.Token.line, joined.Obligation.Token.col)], native.ToArray());
  }

  /// <summary>
  /// Issue 806: joined paths have a goal for each implicit return, not for each path, and a failure is still reported at the
  /// return that fails, as natively. None is reported when all hold.
  /// </summary>
  [Theory]
  [InlineData("y := 2;", 0)]
  [InlineData("y := 1;", 7)]
  [InlineData("y := 2; if (c) { y := 3; }", 10)]
  public async Task AJoinedPostconditionIsReportedAtTheFailingReturn(string last, int line) {
    var branches = string.Concat(Enumerable.Repeat("havoc b; if (b) { z := z + 1; } else { z := z + 2; } ", 5));
    var (first, second) = line == 7 ? (last, "y := 2;") : ("y := 2;", last);
    var program = $$"""
      procedure Q(c: bool) returns (y: int); ensures y == 2;
      implementation Q(c: bool) returns (y: int) {
        var b: bool; var z: int;
        {{branches}}
        if (z > 7) {
          {{first}}
        } else if (z > 6) {
          y := 2;
        } else {
          {{second}}
        }
      }
      """;
    var native = new ConcurrentBag<(int Line, int Column)>();
    Assert.Equal(line == 0 ? VerificationOutcome.Verified : VerificationOutcome.Failed,
      await Native(program, error => native.Add((error.Tok.line, error.Tok.col))));
    var run = await Verify(program, joinThreshold: 0);
    Assert.DoesNotContain(run.Obligations, o => o.Outcome is not (Outcome.Proved or Outcome.Failed));
    var failures = run.Obligations.Where(o => o.Outcome == Outcome.Failed).Select(o => o.Obligation.Token).ToList();
    Assert.Equal(native.ToArray(), failures.Select(token => (token.line, token.col)));
    Assert.Equal(line == 0 ? [] : [line], failures.Select(token => token.line));
    var vacuity = await Verify(program.Replace("ensures y == 2", "ensures false").Replace("y := 2;", "assume false;")
      .Replace("y := 1;", "y := 2;"), joinThreshold: 0);
    Assert.Equal(line == 7 ? VerificationOutcome.Failed : VerificationOutcome.Verified, vacuity.Outcome);
  }

  /// <summary>
  /// Paths that fall off at different tokens share one postcondition site. The worker's return path decides where a
  /// failure is reported. The site itself, which is the location without one, is at the first path to fall off.
  /// </summary>
  [Theory]
  [InlineData("while (*) invariant x >= x; {\n    if (*) {\n      break;\n    }\n  }", 5)]
  [InlineData("if (*) {\n    while (*) invariant x >= x; { x := x + 1; }\n  } else { x := 1; }", 4)]
  [InlineData("if (*) {\n    if (x > 0) { return; }\n  } else { x := 1; }", 4)]
  [InlineData("if (x < 7) {\n  }", 4)]
  [InlineData("if (*) {\n    x := 1;\n  } else { x := 2; }", 5)]
  [InlineData("while (*) invariant x >= x; { x := x + 1; }\n  if (*) {\n    x := 1;\n  } else { x := 2; }", 6)]
  public void AFallOffSiteSharedByPathsIsAtTheFirst(string body, int line) {
    var text = "procedure Q() returns (x: int); ensures x == 5;\nimplementation Q() returns (x: int) {\n  " +
               body + "\n}";
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var lowering = new B3Lowering(program, Assert.Single(program.Implementations));
    Assert.Null(lowering.Unsupported);
    var site = lowering.Obligations.Last(obligation => obligation.Kind == B3ObligationKind.Postcondition).Site;
    Assert.Equal(line, site.tok.line);
    Assert.True(lowering.Lower(lowering.Obligations.Count - 1).ReturnPaths.Count > 1);
  }

  /// <summary>
  /// An earlier failure stays in the aggregate when a later site learns its condition: the second assertion is
  /// proved from the first, and the implementation still fails.
  /// </summary>
  [Fact]
  public async Task AnEarlierFailureStaysInTheAggregate() {
    var program = StateProgram("assert g > 0; assert g > 0;");
    await Agree(program, VerificationOutcome.Failed);
    Assert.Equal([Outcome.Failed, Outcome.Proved], (await Verify(program)).Obligations.Select(o => o.Outcome));
  }

  /// <summary>
  /// The where clause of a global is assumed on entry and after each havoc of it, and nothing constrains a global
  /// without one.
  /// </summary>
  [Fact]
  public async Task AGlobalsWhereClauseIsAssumedOnEntryAndAfterAHavoc() {
    await Agree(StateProgram("assert w >= 0;"), VerificationOutcome.Verified);
    await Agree(StateProgram("w := 0 - 1; havoc w; assert w >= 0;"), VerificationOutcome.Verified);
    await Agree(StateProgram("assert g >= 0;"), VerificationOutcome.Failed);
    await Agree(StateProgram("w := 0 - 1; assert w >= 0;"), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Where clauses that read each other are assumed after the whole havoc, as Boogie assumes them, and only for
  /// what was havocked.
  /// </summary>
  [Theory]
  [InlineData("b := 0; havoc a; assert a < 0;", VerificationOutcome.Verified)]
  [InlineData("havoc a, b; assert a < b && b < 10;", VerificationOutcome.Verified)]
  [InlineData("havoc b, a; assert a < 9;", VerificationOutcome.Verified)]
  [InlineData("a := 20; havoc b; assert a < b;", VerificationOutcome.Failed)]
  [InlineData("havoc a; assert a < 0;", VerificationOutcome.Failed)]
  public async Task CrossDependentWhereClausesAreAssumedAfterTheHavoc(string body, VerificationOutcome expected) =>
    await Agree("procedure Q(); implementation Q() { var a: int where a < b; var b: int where b < 10; " + body + " }",
      expected);

  /// <summary>
  /// Review counterexamples (W1, the review of the state note): native Dafny runs Boogie's EliminateDeadVariables
  /// before it verifies, which removes each local that the implementation never reads or writes, its where clause
  /// with it. The where clause of such a local is not assumed, natively or in B3. Negative controls: the two
  /// counterexamples, and a local read only in another local's where clause, which is removed too, so the other
  /// local's where clause reads an unconstrained value. Positive
  /// controls: the where clause of a local that is read, assigned or havocked is still assumed. Vacuity: with the
  /// used local's where clause assumed, <c>assert false</c> fails.
  /// </summary>
  [Theory]
  [InlineData("var g: int; procedure P(); ensures g > 0; implementation P() { var dead: int where g > 0; }",
    VerificationOutcome.Failed)]
  [InlineData("procedure P(); implementation P() { var d: bool where false; assert false; }", VerificationOutcome.Failed)]
  [InlineData("procedure P(); implementation P() { var a: int where b < 0; var b: int where false; a := a; assert false; }",
    VerificationOutcome.Failed)]
  [InlineData("procedure P(); implementation P() { var d: int where d > 0; assert d > 0; }", VerificationOutcome.Verified)]
  [InlineData("var g: int; procedure P(); ensures g > 0; implementation P() { var u: int where g > 0; u := 1; }",
    VerificationOutcome.Verified)]
  [InlineData("procedure P(); implementation P() { var d: int where d > 0; havoc d; assert d > 0; }", VerificationOutcome.Verified)]
  [InlineData("procedure P(); implementation P() { var a: int where a > b; var b: int where b > 0; assert a > 0; }",
    VerificationOutcome.Failed)]
  [InlineData("procedure P(); implementation P() { var a: int where a > b; var b: int where b > 0; assert a > 0 && b == b; }",
    VerificationOutcome.Verified)]
  [InlineData("procedure P(); implementation P() { var d: int where d > 0; assert d > 0; assert false; }", VerificationOutcome.Failed)]
  public async Task AnUnusedLocalsWhereClauseIsNotAssumed(string program, VerificationOutcome expected) =>
    await Agree(program, expected);

  /// <summary>
  /// Review finding W4: during passification Boogie copies the procedure's output where clauses onto the
  /// implementation's outputs, so natively a havoc of an output assumes the procedure's where clause. The lowering
  /// assumes it only on entry, and is the weaker of the two.
  /// </summary>
  [Fact]
  public async Task AHavocOfAnOutputDoesNotAssumeTheProceduresWhereClause() {
    const string program = "procedure P() returns (r: int where r > 0); implementation P() returns (r: int) { havoc r; assert r > 0; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program));
    Assert.Equal(VerificationOutcome.Failed, (await Verify(program)).Outcome);
    await Agree(program.Replace("havoc r; ", ""), VerificationOutcome.Verified);
  }

  /// <summary>
  /// The where clause of a callee's output formal is assumed after the call's havoc, over the global's new value,
  /// and never before the call's requires is checked. Natively, Boogie also assumes it at the start of the call
  /// (TurnIntoPassiveCmd assumes the where clauses of a StateCmd's locals when it enters one), without substituting
  /// the current incarnations: a global is read at its entry value, the value old reads, and the call's temporaries
  /// are unconstrained. Where the global is unchanged since entry, that proves the requires, and old(g) > 0 after
  /// the call, from the output's where clause; the lowering does not take that premature assumption, and is the
  /// weaker of the two. Where the global has changed (review finding W3), the premature assumption is about the
  /// entry value, so it does not prove the requires natively either.
  /// </summary>
  [Fact]
  public async Task ACalleeOutputsWhereClauseIsNeverAssumedEarly() {
    const string callee = "var g: int; procedure P() returns (r: int where g > 0); {0} modifies g;\n" +
                          "procedure Q(); modifies g; implementation Q() { var x: int; call x := P(); assert {1}; }";
    // After the call: the where clause holds of the new state.
    await Agree(callee.Replace("{0}", "").Replace("{1}", "g > 0"), VerificationOutcome.Verified);
    // Before the call: neither the requires nor anything else about the state before the call follows from the
    // output's where clause. Native Boogie proves both.
    foreach (var premature in new[] {
               callee.Replace("{0}", "requires g > 0;").Replace("{1}", "true"),
               callee.Replace("{0}", "").Replace("{1}", "old(g) > 0")
             }) {
      Assert.Equal(VerificationOutcome.Verified, await Native(premature));
      Assert.Equal(VerificationOutcome.Failed, (await Verify(premature)).Outcome);
    }
    await Agree(callee.Replace("{0}", "requires g > 0;").Replace("{1}", "true").Replace("var x: int; call", "var x: int; g := 0; call"),
      VerificationOutcome.Failed);
  }

  /// <summary>
  /// Free contracts are assumed exactly where Boogie assumes them: a free requires neither checked at a call nor
  /// assumed there without <c>{:always_assume}</c>; a free ensures assumed at a call, and neither checked nor
  /// assumed at a return without <c>{:always_assume}</c>; a free call checks no requires.
  /// </summary>
  [Theory]
  [InlineData("procedure P(); free requires g > 0;", "call P(); assert g > 0;", VerificationOutcome.Failed)]
  [InlineData("procedure P(); free requires {:always_assume} g > 0;", "call P(); assert g > 0;", VerificationOutcome.Verified)]
  [InlineData("procedure P(); modifies g; free ensures g > 0;", "call P(); assert g > 0;", VerificationOutcome.Verified)]
  [InlineData("procedure P(); requires g > 0;", "call P();", VerificationOutcome.Failed)]
  [InlineData("procedure P(); requires g > 0;", "free call P();", VerificationOutcome.Verified)]
  [InlineData("procedure P(); requires g > 0;", "free call P(); assert g > 0;", VerificationOutcome.Failed)]
  [InlineData("procedure P(); requires false;", "free call P(); assert false;", VerificationOutcome.Failed)]
  public async Task FreeContractsAreAssumedOnlyWhereBoogieAssumesThem(string callee, string body, VerificationOutcome expected) =>
    await Agree("var g: int;\n" + callee + "\nprocedure Q(); modifies g; implementation Q() { " + body + " }", expected);

  /// <summary>A free ensures of the implementation is not checked at its return, nor assumed there without <c>{:always_assume}</c>.</summary>
  [Fact]
  public async Task AFreeEnsuresIsNotCheckedAtAReturn() {
    await Agree("var g: int; procedure Q(); free ensures g > 0; implementation Q() { }", VerificationOutcome.Verified);
    await Agree("var g: int; procedure Q(); free ensures g > 0; ensures g > 0; implementation Q() { }", VerificationOutcome.Failed);
    await Agree("var g: int; procedure Q(); free ensures {:always_assume} g > 0; ensures g > 0; implementation Q() { }",
      VerificationOutcome.Verified);
  }

  /// <summary>
  /// Acceptance of P5 (the audit of https://github.com/erniecohen/dafny/issues/122): free and checked clauses keep
  /// their source order. At a return and at a call Boogie walks the clauses in order, checking each checked one and
  /// assuming each always-assumed free one (DesugarReturns.InjectPostConditions, CallCmd.ComputeDesugaring), so a
  /// free clause written after a checked one is not a hypothesis of that check. The implementation's own free
  /// requires is assumed on entry, and gives no more than it says. Each pair is a good and a bad program.
  /// </summary>
  [Theory]
  [InlineData("procedure Q(); ensures g > 0; free ensures {:always_assume} g > 0; implementation Q() { }",
    VerificationOutcome.Failed)]
  [InlineData("procedure Q(); free ensures {:always_assume} g > 0; ensures g > 0; implementation Q() { }",
    VerificationOutcome.Verified)]
  [InlineData("procedure P(); requires g > 0; free requires {:always_assume} g > 0;\n" +
              "procedure Q(); implementation Q() { call P(); }", VerificationOutcome.Failed)]
  [InlineData("procedure P(); free requires {:always_assume} g > 0; requires g > 0;\n" +
              "procedure Q(); implementation Q() { call P(); }", VerificationOutcome.Verified)]
  [InlineData("procedure Q(); free requires g > 0; implementation Q() { assert g > 0; }", VerificationOutcome.Verified)]
  [InlineData("procedure Q(); free requires g > 0; implementation Q() { assert g > 1; }", VerificationOutcome.Failed)]
  public async Task FreeAndCheckedClausesKeepTheirOrder(string program, VerificationOutcome expected) =>
    await Agree("var g: int;\n" + program, expected);

  /// <summary>
  /// Acceptance of P5: a simultaneous assignment evaluates every right-hand side before it assigns any target, for
  /// globals and locals alike. The bad programs verify under a lowering that assigns one target at a time.
  /// </summary>
  [Theory]
  [InlineData("g := 1; h := 2; g, h := h, g; assert g == 2 && h == 1;", VerificationOutcome.Verified)]
  [InlineData("g := 1; h := 2; g, h := h, g; assert g == h;", VerificationOutcome.Failed)]
  [InlineData("x := 1; g := 2; x, g := g, x; assert x == 2 && g == 1;", VerificationOutcome.Verified)]
  [InlineData("x := 1; g := 2; x, g := g, x; assert x == g;", VerificationOutcome.Failed)]
  public async Task ASimultaneousAssignmentReadsEveryValueFirst(string body, VerificationOutcome expected) =>
    await Agree(StateProgram(body), expected);

  /// <summary>
  /// Acceptance of P5: an earlier failure stays in the aggregate when a later site learns its condition, also when
  /// the earlier site is a call's requires or a loop invariant on entry. In each, the last obligation listed is a
  /// check of the failing condition, proved only because the earlier site is assumed after it.
  /// </summary>
  [Fact]
  public async Task AnEarlierFailureOfAnySiteKindStaysInTheAggregate() {
    var precondition = "var g: int; procedure P(); requires g > 0;\n" +
                       "procedure Q(); modifies g; implementation Q() { call P(); assert g > 0; }";
    await Agree(precondition, VerificationOutcome.Failed);
    Assert.Equal([Outcome.Failed, Outcome.Proved], (await Verify(precondition)).Obligations.Select(o => o.Outcome));
    var invariant = LoopProgram("x := 1; while (*) invariant x == 0; { } assert x == 0;");
    await Agree(invariant, VerificationOutcome.Failed);
    var outcomes = (await Verify(invariant)).Obligations.Select(o => o.Outcome).ToList();
    Assert.Equal(Outcome.Failed, outcomes[0]);
    Assert.All(outcomes.Skip(1), outcome => Assert.Equal(Outcome.Proved, outcome));
  }

  /// <summary>
  /// An assignment to a map location assigns the whole updated map (Boogie's AsSimpleAssignCmd). Before P5 such a
  /// target was skipped, so the map kept its value: the first row verified under B3, an unsoundness witness.
  /// </summary>
  [Theory]
  [InlineData("assume a[0] == 0; a[0] := 1; assert a[0] == 0;", VerificationOutcome.Failed)]
  [InlineData("c := a; a[0] := 1; assert a == c;", VerificationOutcome.Failed)]
  [InlineData("a[0] := 1; assert a[0] == 1;", VerificationOutcome.Verified)]
  [InlineData("assume a[1] == 5; a[0] := 1; assert a[1] == 5;", VerificationOutcome.Verified)]
  [InlineData("m[0][1] := 2; assert m[0][1] == 2;", VerificationOutcome.Verified)]
  [InlineData("assume m[0][2] == 3; m[0][1] := 2; assert m[0][2] == 3;", VerificationOutcome.Verified)]
  [InlineData("assume m[0][1] == 3; m[0][1] := 2; assert m[0][1] == 3;", VerificationOutcome.Failed)]
  [InlineData("assume a[0] == 4 && x == 9; a[0], x := x, a[0]; assert a[0] == 9 && x == 4;", VerificationOutcome.Verified)]
  [InlineData("assume a[0] == 4 && x == 9; a[0], x := x, a[0]; assert x == 9;", VerificationOutcome.Failed)]
  public async Task AnAssignmentToAMapLocationAssignsTheMap(string body, VerificationOutcome expected) =>
    await Agree("function Poly<T>(x: T): T;\nprocedure Q(); implementation Q() { var a, c: [int]int; var m: [int][int]int; var x: int; " +
                body + " }", expected);

  /// <summary>The lowered program declares each modeled global, keeps its entry value for old, and keeps a frame value at a call.</summary>
  [Fact]
  public void TheStateIsDeclaredAndSnapshotted() {
    var lowered = Lowered(StateProgram("call P(); assert g == old(g) + 1;"));
    Assert.Contains("var S.g: int\n", lowered);
    Assert.Contains("val O.g: int := S.g\n", lowered);
    Assert.Contains("reinit S.g\n", lowered);
    Assert.DoesNotContain("reinit S.h", lowered);
    Assert.Contains("check (S.g == (O.g + 1))", lowered);
  }

  // Wildcard call arguments, call P(*), written here P(wildcard) (see Wildcard). Boogie havocs a fresh temporary for
  // each wildcard, checks one assertion that some values of the wildcards satisfy every checked requires together,
  // then assumes every requires that is not free over the arguments and the havocked values, a free call's too
  // (CallCmd.ComputeDesugaring). The existential has no trigger: Z3 infers one from the requires, so f and h give
  // it instances (f(3), h(4)); over arithmetic alone, natively and in B3 alike, it is not proved.

  private const string Wildcards =
    "var g: int;\n" +
    "function f(x: int): bool; function h(x: int): bool; axiom f(3) && h(4);\n" +
    "procedure P(x: int, y: int); requires f(x); requires 0 < x && x < y; modifies g; ensures g == x + y;\n" +
    "procedure B(x: int); requires f(x); requires h(x);\n" +
    "procedure G(x: int); requires f(x) && x > g;\n" +
    "procedure R(x: int); requires f(x) && g > 0;\n" +
    "procedure F(x: int); requires false;\n" +
    "procedure Q(); modifies g; implementation Q() { var a: int; {0} }";

  /// <summary>
  /// Positive controls: the existential is proved from the other argument's value and from the state; a wildcard's
  /// value after the call satisfies the requires, which the ensures then speak of; and a free call with a wildcard
  /// assumes the requires that are not free, which a free call without one does not
  /// (<see cref="FreeContractsAreAssumedOnlyWhereBoogieAssumesThem"/>), even <c>requires false</c>.
  /// </summary>
  [Theory]
  [InlineData("call P(wildcard, 5);")]
  [InlineData("a := 5; call P(wildcard, a); assert g > 5 && g < 10;")]
  [InlineData("g := 1; call G(wildcard);")]
  [InlineData("free call R(wildcard); assert g > 0;")]
  [InlineData("free call F(wildcard); assert false;")]
  public async Task AWildcardIsCheckedAsBoogiesExistential(string body) =>
    await Agree(Wildcards.Replace("{0}", body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: the checked requires hold together, not one by one (f(3) and h(4) each witness one requires
  /// of B, nothing both); the other argument's value and the state are read; and nothing more is known of a
  /// wildcard's value than the requires. Vacuity: <c>false</c> stays unproved after the call's assumptions. And over
  /// arithmetic alone the existential is not proved, natively either.
  /// </summary>
  [Theory]
  [InlineData("call B(wildcard);")]
  [InlineData("call P(wildcard, 3);")]
  [InlineData("g := 7; call G(wildcard);")]
  [InlineData("call P(wildcard, 5); assert g > 6;")]
  [InlineData("call P(wildcard, 5); assert false;")]
  [InlineData("free call R(wildcard); assert g > 1;")]
  [InlineData("call P(3, wildcard);")]
  public async Task AWildcardKnowsNothingMore(string body) =>
    await Agree(Wildcards.Replace("{0}", body), VerificationOutcome.Failed);

  /// <summary>
  /// A call with a wildcard has one obligation, an assertion at the call, not one per requires: the existential over
  /// the wildcard, with the other argument's value. The wildcard's value after the check is a fresh variable.
  /// </summary>
  [Fact]
  public async Task AWildcardCallHasOneAssertion() {
    var program = Wildcards.Replace("{0}", "call B(wildcard);");
    var obligation = Assert.Single((await Verify(program)).Obligations);
    Assert.Equal(B3ObligationKind.Assertion, obligation.Obligation.Kind);
    var assertion = Assert.IsType<Bpl.AssertCmd>(obligation.Obligation.Site);
    Assert.IsType<Bpl.ExistsExpr>(assertion.Expr);
    var lowered = Lowered(Wildcards.Replace("{0}", "call P(wildcard, 5);"));
    Assert.Contains("var G.t0: int\n", lowered);
    Assert.Contains("val G.t1: int := 5\n", lowered);
    Assert.Matches(@"check \(exists (G\.q\d+): int .*\(\1 < G\.t1\)", lowered);
    // The next obligation is after the call, and knows the requires of the wildcard's value.
    var after = Lowered(Wildcards.Replace("{0}", "call P(wildcard, 5); assert g > 6;"), obligation: 1);
    Assert.Contains("var G.t0: int\n", after);
    Assert.Contains("val G.t1: int := 5\n", after);
    Assert.Contains("assume (G.t0 < G.t1)\n", after);
  }

  /// <summary>
  /// A free <c>{:always_assume}</c> requires that reads a wildcard is dropped, and the loss recorded: Boogie assumes it
  /// with the existential's bound variable outside its binder, and native verification of that program fails with an
  /// internal error. One that reads no wildcard is assumed as at any call.
  /// </summary>
  [Fact]
  public async Task AnAlwaysAssumedRequiresOverAWildcardIsDropped() {
    const string callee = "var g: int; procedure A(x: int); free requires {:always_assume} {0};\n" +
                          "procedure Q(); modifies g; implementation Q() { call A(wildcard); assert g > 0; }";
    var reading = callee.Replace("{0}", "x > 0 && x < g");
    await Assert.ThrowsAnyAsync<Exception>(() => Native(reading));
    Assert.Equal(VerificationOutcome.Failed, (await Verify(reading)).Outcome);
    Assert.Contains(Lowering(reading).Losses, loss => loss.Contains("the variable x"));
    await Agree(callee.Replace("{0}", "g > 0"), VerificationOutcome.Verified);
  }

  // Loops (P6, https://github.com/erniecohen/dafny/issues/123). Boogie turns a while into a head holding the
  // invariants, prunes blocks after a literal false, and cuts each surviving back edge (RemoveBackEdges.cs): it checks
  // the checked invariants on entry and at the back edge, havocs at the head what the natural loop assigns, and assumes
  // the invariants there. A parsed `true` is not Boogie's Expr.True object, so a parsed `while (true)` keeps its exit
  // block, under `assume !true`.

  private const string Loops =
    "var w: int where w >= 0;\n" +
    "procedure W(); modifies w;\n" +
    "procedure Q() returns (r: int); modifies w; ensures r >= 0;\n" +
    "implementation Q() returns (r: int) { var x: int; var y: int; r := 0; {0} }";

  private static string LoopProgram(string body) => Loops.Replace("{0}", body);

  /// <summary>
  /// Positive controls: an invariant established and maintained proves what follows the loop with the negated guard;
  /// a break leaves the loop with what held there; what only an exiting path assigns (a break, or a literal
  /// <c>assume false</c>) is not havocked, as Boogie's natural loop leaves it out; a call in the loop havocs its frame
  /// and assumes the global's where clause at the head; a free invariant is assumed at the head and never checked;
  /// a loop with no surviving back edge is straight-line code; nested loops; a return inside a loop checks the
  /// postcondition.
  /// </summary>
  [Theory]
  [InlineData("x := 0; while (x < 10) invariant x <= 10; { x := x + 1; } assert x == 10;")]
  [InlineData("x := 0; while (true) { if (x > 3) { break; } x := x + 1; } assert x > 3;")]
  [InlineData("x := 0; while (*) { assert x == 0; if (*) { x := 1; break; } }")]
  [InlineData("x := 0; while (*) { assert x == 0; if (*) { x := 1; assume false; } }")]
  [InlineData("x := 0; while (*) { assert x == 0; y := 1; }")]
  [InlineData("while (*) { call W(); } assert w >= 0;")]
  [InlineData("x := 5; while (*) free invariant x == 0; { x := 1; } assert x == 0;")]
  [InlineData("x := 1; while (*) invariant x == 1; { x := 2; return; } assert x == 1;")]
  [InlineData("x := 0; while (*) invariant x >= 0; { y := 0; while (y < x) invariant y <= x; { y := y + 1; } x := x + y + 1; } assert x >= 0;")]
  [InlineData("x := 0; while (*) invariant x >= 0; { if (*) { r := x; return; } x := x + 1; }")]
  [InlineData("x := 0; while (true) invariant x >= 0; { x := x + 1; } assert false;")]
  public async Task ALoopIsCutAsBoogieCutsIt(string body) =>
    await Agree(LoopProgram(body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: an invariant that fails on entry, or is not maintained; the negated guard is all that is known
  /// after the loop, with the invariant; what the loop assigns is arbitrary at the head, also through a nested loop
  /// and a call; a break skips the rest of the body; only the global's where clause holds after a call; an invariant
  /// with no surviving back edge is still checked, as an assertion; a return in a loop that breaks its postcondition;
  /// and vacuity: <c>false</c> is not proved after a loop that can exit.
  /// </summary>
  [Theory]
  [InlineData("x := 1; while (*) invariant x == 0; { }")]
  [InlineData("x := 0; while (*) invariant x == 0; { x := x + 1; }")]
  [InlineData("x := 0; while (x < 10) invariant x <= 10; { x := x + 1; } assert x == 9;")]
  [InlineData("x := 0; while (*) { assert x == 0; x := 1; }")]
  [InlineData("x := 0; while (*) { assert x == 0; y := 0; while (*) { x := 1; } }")]
  [InlineData("x := 0; while (true) { if (x > 3) { break; } x := x + 1; } assert x > 4;")]
  [InlineData("x := 0; while (true) { if (*) { break; } x := 1; } assert x == 1;")]
  [InlineData("while (*) { call W(); } assert w >= 1;")]
  [InlineData("x := 2; while (*) invariant x == 1; { return; }")]
  [InlineData("x := 0; while (*) invariant x >= 0; { if (*) { r := x - 1; return; } x := x + 1; }")]
  [InlineData("x := 0; while (x < 10) invariant x <= 10; { x := x + 1; } assert false;")]
  [InlineData("x := 0; while (*) invariant x >= 0; { assert false; }")]
  public async Task ALoopKnowsNothingMore(string body) =>
    await Agree(LoopProgram(body), VerificationOutcome.Failed);

  /// <summary>
  /// An invariant failing on entry and one failing to be maintained are reported as Boogie reports them, with their
  /// own obligation kinds; without a surviving back edge the invariant is an ordinary assertion, not an entry check.
  /// </summary>
  [Theory]
  [InlineData("x := 1; while (*) invariant x == 0; { }", B3ObligationKind.InvariantEntry)]
  [InlineData("x := 0; while (*) invariant x == 0; { x := x + 1; }", B3ObligationKind.InvariantMaintained)]
  [InlineData("x := 2; while (*) invariant x == 1; { return; }", B3ObligationKind.Assertion)]
  public async Task AFailingInvariantHasItsNativeKind(string body, B3ObligationKind kind) {
    var result = await Verify(LoopProgram(body));
    var failed = Assert.Single(result.Obligations, o => B3VerificationResult.IsFailure(o.Outcome));
    Assert.Equal(kind, failed.Obligation.Kind);
    var information = B3VerificationResult.Describe(failed.Obligation,
      new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null));
    Assert.Equal(kind switch {
      B3ObligationKind.InvariantEntry => VCGeneration.ErrorKind.InvariantEntry,
      B3ObligationKind.InvariantMaintained => VCGeneration.ErrorKind.InvariantMaintainance,
      _ => VCGeneration.ErrorKind.Assertion
    }, information.Kind);
  }

  /// <summary>
  /// The cut's structure: the entry check before the havoc, the havoc of exactly what the natural loop assigns, the
  /// head's assumptions, and the maintenance check before the cut back edge, which ends the path. A variable assigned only on a path that
  /// leaves the loop is not havocked.
  /// </summary>
  [Fact]
  public void TheCutHavocsTheNaturalLoopOnly() {
    var program = LoopProgram("x := 0; y := 0; while (x < 10) invariant x <= 10; { if (*) { y := 1; break; } x := x + 1; }");
    const string invariant = "(V.x <= 10)";
    // The entry check is before the havoc, and nothing follows it.
    var first = Lowered(program);
    Assert.Contains($"check {invariant}", first);
    Assert.DoesNotContain("reinit", first);
    // The maintenance check and the postcondition come after the entry condition, the havoc and the head's assumption.
    foreach (var (obligation, last) in new[] { (1, $"check {invariant}"), (2, "return\n"), (2, "check (V.r >= 0)") }) {
      var lowered = Lowered(program, obligation: obligation);
      var entry = lowered.IndexOf($"assume {invariant}", StringComparison.Ordinal);
      var havoc = lowered.IndexOf("reinit V.x", StringComparison.Ordinal);
      var head = lowered.LastIndexOf($"assume {invariant}", StringComparison.Ordinal);
      var end = lowered.IndexOf(last, StringComparison.Ordinal);
      Assert.True(0 <= entry && entry < havoc && havoc < head && head < end, lowered);
      Assert.DoesNotContain("reinit V.y", lowered);
    }
    Assert.Contains("exit G.loop0", Lowered(program, obligation: 2));
  }

  /// <summary>
  /// Paths Boogie prunes are not explored: nothing a block holding a literal <c>assume false</c> leads to is checked,
  /// natively or here, so the assertion in the if after it is not an obligation (the other two are the final assertion and the postcondition).
  /// An if whose branches hold nothing is left out; it would only double the paths after it.
  /// </summary>
  [Fact]
  public async Task PrunedPathsAndEmptyBranchesAreNotExplored() {
    var pruned = LoopProgram("x := 0; if (*) { assume false; if (*) { assert x == 1; } } assert x == 0;");
    await Agree(pruned, VerificationOutcome.Verified);
    Assert.Equal(2, (await Verify(pruned)).Obligations.Count);
    var empty = Lowered(LoopProgram("x := 0; if (x > 7) { } else { } assert x == 0;"));
    Assert.DoesNotContain("7", empty);
  }

  /// <summary>
  /// Acceptance of P6 (the audit of https://github.com/erniecohen/dafny/issues/123): nondeterministic and guarded
  /// branches never drop a failing path. Each bad program fails on one arm only: the then arm, the else arm, the last
  /// arm of an else-if chain, a nested arm, the arm of a guarded if the guard selects, one label of a two-label goto,
  /// and a postcondition at the end that only one arm breaks. The good programs hold on every arm.
  /// </summary>
  [Theory]
  [InlineData("x := 0; if (*) { x := 1; } else { } assert x == 0;", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { } else { x := 1; } assert x == 0;", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { } else { assert x == 1; }", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { x := 1; } else if (*) { x := 2; } else { x := 3; } assert x != 3;", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { x := 1; } else if (*) { x := 2; } else { x := 3; } assert x != 2;", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { if (*) { } else { x := 1; } } assert x == 0;", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (x == 0) { x := 1; } else { } assert x == 0;", VerificationOutcome.Failed)]
  [InlineData("x := 0; goto A, B; A: x := 1; goto C; B: x := 2; C: assert x == 2;", VerificationOutcome.Failed)]
  [InlineData("if (*) { r := 0 - 1; }", VerificationOutcome.Failed)]
  [InlineData("x := 0; if (*) { x := 1; } else if (*) { x := 2; } else { x := 3; } assert 1 <= x && x <= 3;",
    VerificationOutcome.Verified)]
  [InlineData("x := 0; if (*) { if (*) { x := 1; } else { x := 1; } } else { x := 1; } assert x == 1;", VerificationOutcome.Verified)]
  [InlineData("x := 0; if (x == 0) { x := 1; } else { assert false; } assert x == 1;", VerificationOutcome.Verified)]
  [InlineData("if (*) { r := 1; } else { r := 2; }", VerificationOutcome.Verified)]
  public async Task NoBranchDropsAFailingPath(string body, VerificationOutcome expected) =>
    await Agree(LoopProgram(body), expected);

  /// <summary>
  /// Acceptance of P6: rarely reached assertions. Each bad program fails only on a path that a single guard value
  /// selects: one iteration of a loop of a thousand, the end of a loop of a thousand, three nested arms, and one label
  /// of a goto followed by a guard. The good programs hold there.
  /// </summary>
  [Theory]
  [InlineData("x := 0; while (x < 1000) invariant 0 <= x && x <= 1000; { if (x == 999) { assert x != 999; } x := x + 1; }",
    VerificationOutcome.Failed)]
  [InlineData("x := 0; while (x < 1000) invariant 0 <= x && x <= 1000; { x := x + 1; } if (x == 1000) { assert x == 999; }",
    VerificationOutcome.Failed)]
  [InlineData("x := 0; y := 0; if (*) { x := 1; if (*) { y := 1; if (x == y) { assert x == 2; } } }", VerificationOutcome.Failed)]
  [InlineData("x := 0; goto A, B; A: x := 1; goto C; B: x := 2; C: if (x == 2) { assert x == 1; }", VerificationOutcome.Failed)]
  [InlineData("x := 0; while (x < 1000) invariant 0 <= x && x <= 1000; { if (x == 999) { assert x + 1 == 1000; } x := x + 1; }",
    VerificationOutcome.Verified)]
  [InlineData("x := 0; y := 0; if (*) { x := 1; if (*) { y := 1; if (x == y) { assert x == 1; } } }", VerificationOutcome.Verified)]
  public async Task ARarelyReachedAssertionIsChecked(string body, VerificationOutcome expected) =>
    await Agree(LoopProgram(body), expected);

  /// <summary>
  /// Acceptance of P6: a free invariant follows the documented source schedule. It is assumed at the head only: not
  /// before the loop, so neither an earlier assertion nor the entry check of a checked invariant learns it; not at the
  /// back edge, so the maintenance check of a checked invariant does not learn it there; and not inside the body after
  /// an assignment. At the head it is a hypothesis of the maintenance check and of what follows the loop. And a loop
  /// that assigns a global directly havocs it at the head, where the global's where clause is assumed.
  /// </summary>
  [Theory]
  [InlineData("x := 1; while (*) free invariant x == 0; invariant x == 0; { }", VerificationOutcome.Failed)]
  [InlineData("x := 0; while (*) free invariant x == 0; invariant x == 0; { x := x + 1; }", VerificationOutcome.Failed)]
  [InlineData("x := 5; assert x == 0; while (*) free invariant x == 0; { x := 1; }", VerificationOutcome.Failed)]
  [InlineData("x := 5; while (*) free invariant x >= 0; { x := 0 - 1; assert x >= 0; }", VerificationOutcome.Failed)]
  [InlineData("x := 0; y := 0; while (*) free invariant y == 0; invariant x == 0; { x := y; y := y; }", VerificationOutcome.Verified)]
  [InlineData("x := 5; while (*) free invariant x >= 0; { x := 0 - 1; } assert x >= 0;", VerificationOutcome.Verified)]
  [InlineData("w := 0; while (*) { assert w == 0; w := 1; }", VerificationOutcome.Failed)]
  [InlineData("w := 0; while (*) { w := w + 1; } assert w >= 1;", VerificationOutcome.Failed)]
  [InlineData("w := 0; while (*) { w := w + 1; } assert w >= 0;", VerificationOutcome.Verified)]
  public async Task AFreeInvariantIsAssumedAtTheHeadOnly(string body, VerificationOutcome expected) =>
    await Agree(LoopProgram(body), expected);

  /// <summary>
  /// Acceptance of P5 and P6: the postcondition is checked on every normal return, also at the end of the body when
  /// control reaches it through a goto to a label there (also when only the jump reaches it), or by leaving a loop
  /// through a break (also a loop whose guard is the literal true, which only a break leaves).
  /// </summary>
  [Theory]
  [InlineData("if (*) { r := 0 - 1; goto A; } r := 1; A: assume true;", VerificationOutcome.Failed)]
  [InlineData("if (*) { r := 2; goto A; } r := 1; A: assume true;", VerificationOutcome.Verified)]
  [InlineData("if (*) { r := 0 - 1; goto A; } return; A: assume true;", VerificationOutcome.Failed)]
  [InlineData("if (*) { r := 2; goto A; } return; A: assume true;", VerificationOutcome.Verified)]
  [InlineData("while (*) { if (*) { r := 0 - 1; break; } }", VerificationOutcome.Failed)]
  [InlineData("while (*) { if (*) { r := 3; break; } }", VerificationOutcome.Verified)]
  [InlineData("while (true) { if (*) { r := 0 - 1; break; } }", VerificationOutcome.Failed)]
  [InlineData("while (true) { if (*) { r := 3; break; } }", VerificationOutcome.Verified)]
  public async Task APostconditionIsCheckedAtTheEndReachedByAJump(string body, VerificationOutcome expected) =>
    await Agree(LoopProgram(body), expected);

  // Gotos (P6 M2). Dafny translates break, continue and a break out of a labeled block to a goto forward to a label of
  // an enclosing statement list (after_N, continue_N). Boogie's blocks jump to the block of the label, and its loop
  // cutting computes back edges and natural loops on that graph, so a continue reaches the loop's back edge, and a
  // path that jumps out of a loop is not in its natural loop.

  /// <summary>
  /// Positive controls: a goto skips the rest of its list, and what it skips is unreachable; a goto out of an if, out
  /// of a loop, and out of two loops at once (break outer); a goto to a later label in the loop's body (continue)
  /// reaches the back edge; what only a path jumping out of the inner loop assigns is not havocked by it (continue
  /// outer); a goto with two labels; the shape of Dafny's break out of a labeled block.
  /// </summary>
  [Theory]
  [InlineData("x := 0; goto A; x := 1; A: assert x == 0;")]
  [InlineData("x := 0; if (*) { x := 1; goto A; } x := 2; A: assert x >= 1;")]
  [InlineData("x := 0; while (x < 10) invariant x <= 10; { if (*) { x := x + 1; goto C; } x := x + 1; C: assert x <= 10; } assert x == 10;")]
  [InlineData("x := 0; while (true) invariant x >= 0; { if (x > 3) { goto B; } x := x + 1; } B: assert x > 3;")]
  [InlineData("x := 0; y := 0; while (*) invariant x >= 0 && y >= 0; { y := 0; while (true) invariant y >= 0; { if (y > 2) { goto Out; } y := y + 1; } } Out: assert x >= 0 && y >= 0;")]
  [InlineData("x := 0; while (*) invariant x >= 0; { y := 0; while (*) { assert y == 0; if (*) { y := 1; goto C; } } C: x := x + 1; }")]
  [InlineData("x := 0; goto A, B; A: x := 1; goto C; B: x := 2; C: assert x > 0;")]
  [InlineData("x := 0; if (x < 0) { x := 1; goto after; } else { } x := x + 2; after: assert x == 2;")]
  public async Task AGotoJumpsAsBoogieJumps(string body) =>
    await Agree(LoopProgram(body), VerificationOutcome.Verified);

  /// <summary>
  /// Negative controls: the jump carries what held at the goto, and nothing more; a continue still checks that the
  /// invariant is maintained; a goto out of a loop knows only the loop's state there; the inner loop havocs what its
  /// own back edge reaches; the outer loop havocs what a continue of it from the inner loop assigns; a goto with two
  /// labels takes either; and vacuity: <c>false</c> is not proved after a goto.
  /// </summary>
  [Theory]
  [InlineData("x := 0; if (*) { x := 1; goto A; } A: assert x == 0;")]
  [InlineData("x := 0; while (*) invariant x == 0; { if (*) { x := 1; goto C; } C: assume true; }")]
  [InlineData("x := 0; while (true) { if (*) { goto B; } x := 1; } B: assert x == 1;")]
  [InlineData("while (*) { y := 0; while (*) { assert y == 0; if (*) { y := 1; goto C; } y := 2; } C: assume true; }")]
  [InlineData("x := 0; while (*) { assert x == 0; while (*) { if (*) { x := 1; goto C; } } C: assume true; }")]
  [InlineData("x := 0; goto A, B; A: x := 1; goto C; B: x := 2; C: assert x == 1;")]
  [InlineData("x := 0; goto A; A: assert false;")]
  public async Task AGotoKnowsNothingMore(string body) =>
    await Agree(LoopProgram(body), VerificationOutcome.Failed);

  /// <summary>
  /// A goto is an exit of a labeled block that closes before its target, and a path that jumps out of the inner loop
  /// is not in its natural loop: the inner loop havocs only the inner counter, the outer one both.
  /// </summary>
  [Fact]
  public void AGotoExitsTheBlockBeforeItsLabel() {
    var lowered = Lowered(LoopProgram("x := 0; while (*) { y := 0; while (*) { if (*) { x := 1; goto C; } y := y + 1; } C: assert w >= 0; }"));
    Assert.Contains("exit G.label0", lowered);
    var outer = lowered.IndexOf("G.loop0: {", StringComparison.Ordinal);
    var inner = lowered.IndexOf("G.loop1: {", StringComparison.Ordinal);
    var region = lowered.IndexOf("G.label0: {", StringComparison.Ordinal);
    Assert.True(0 <= outer && outer < region && region < inner, lowered);
    var innerHead = lowered[inner..lowered.IndexOf("choose", inner, StringComparison.Ordinal)];
    Assert.Contains("reinit V.y", innerHead);
    Assert.DoesNotContain("reinit V.x", innerHead);
    var outerHead = lowered[outer..region];
    Assert.Contains("reinit V.x", outerHead);
    Assert.Contains("reinit V.y", outerHead);
  }

  /// <summary>
  /// What stays outside: a labeled break makes the implementation unsupported, and so does a goto that is not a
  /// forward jump within enclosing statement lists (backward, which makes a back edge to a block that is not a loop
  /// head, or into a nested statement), irreducible control flow, and any loop under options that change how Boogie
  /// cuts loops. Boogie gives a break the semantic successor of its loop, which is the enclosing loop's own statement
  /// when the loop ends a branch of an if that ends the enclosing loop's body: the jump re-runs the commands
  /// before that loop, and makes their block a second loop head, so it is not the structured exit B3 would lower.
  /// There native Boogie proves an invariant the structured reading breaks; B3 does not lower it.
  /// </summary>
  [Fact]
  public async Task WhatTheLoopLoweringDoesNotModelIsUnsupported() {
    var labeled = await Verify(LoopProgram("x := 0; L: while (*) { break L; }"), true);
    Assert.Equal("the implementation contains a labeled break", labeled.Unsupported);
    var backward = await Verify(LoopProgram("x := 0; A: x := x + 1; goto A;"), true);
    Assert.Equal("a back edge jumps to the block A, which is not the head of a loop", backward.Unsupported);
    var irreducible = await Verify(LoopProgram("x := 0; if (*) { goto A; } else { goto B; } A: x := 1; goto B; B: x := 2; goto A;"), true);
    Assert.Equal("the implementation's control flow is irreducible", irreducible.Unsupported);
    var into = await Verify(LoopProgram("x := 0; goto A; if (*) { A: x := 1; }"), true);
    Assert.StartsWith("the goto at line 4 jumps to A, which is not later", into.Unsupported);
    var successor = LoopProgram("x := 0; while (*) invariant x == 0; { if (*) { while (true) { x := 1; break; } } }");
    Assert.Equal(VerificationOutcome.Verified, await Native(successor));
    Assert.EndsWith("which is not the head of a loop", (await Verify(successor, true)).Unsupported);
    // And the other way: the second head havocs what its loop assigns before the commands it re-runs, so natively the
    // invariant fails on entry, where the structured reading proves it. (The block re-run starts with an assignment:
    // were it to start with an assertion, such as the entry check of the enclosing loop, which head Boogie happens to
    // cut first would decide whether that assertion became an invariant of the second head.)
    var rerun = LoopProgram("x := 0; if (*) { y := 1; } y := 0; while (*) invariant x == 0; { if (*) { while (true) { x := x; break; } } }");
    Assert.Equal(VerificationOutcome.Failed, await Native(rerun));
    Assert.EndsWith("which is not the head of a loop", (await Verify(rerun, true)).Unsupported);
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Null(B3VerificationWork.NonstandardLoops(options));
    options.LoopUnrollCount = 2;
    options.KInductionDepth = 1;
    var why = B3VerificationWork.NonstandardLoops(options);
    Assert.Equal("the B3 backend does not model /loopUnroll, /kInductionDepth", why);
    Assert.Equal(0, Bpl.Parser.Parse(LoopProgram("while (*) { }"), "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var lowering = new B3Lowering(program, Assert.Single(program.Implementations), nonstandardLoops: why);
    Assert.Equal($"the implementation contains a loop, and {why}", lowering.Unsupported);
  }

  private const string VisibilityDefinitions = """
    function f(x: int): int uses {
      hideable axiom (forall x: int :: { f(x) } f(x) == 42);
    }
    function g(x: int): int uses {
      hideable axiom (forall x: int :: { g(x) } g(x) == 72);
    }
    revealed function prelude(x: int): int uses {
      hideable axiom (forall x: int :: { prelude(x) } prelude(x) == 1);
    }
    function contract(x: int): int uses {
      axiom (forall x: int :: { contract(x) } contract(x) == 2);
    }
    """;

  [Theory]
  [InlineData("assert f(0) == 42; hide f; assert f(0) == 42; assert f(1) == 42;", true, true, false)]
  [InlineData("hide *; reveal f; assert f(0) == 42; assert g(0) == 72;", true, false)]
  [InlineData("hide *; reveal f; hide f; assert f(0) == 42; reveal *; assert g(0) == 72;", false, true)]
  [InlineData("hide f; hide *; assert f(0) == 42; reveal f; reveal *; assert f(1) == 42;", false, true)]
  [InlineData("hide f; reveal f; assert f(0) == 42; assert false;", true, false)]
  [InlineData("hide *; assert prelude(0) == 1; assert contract(0) == 2; assert false;", true, true, false)]
  [InlineData("hide *; push; reveal f; push; hide f; assert f(0) == 42; pop; assert f(1) == 42; pop; assert f(2) == 42;", false, true, false)]
  [InlineData("hide *; if (*) { push; reveal f; assert f(0) == 42; pop; } else { assert f(1) == 42; } assert f(2) == 42;", true, false, false)]
  [InlineData("hide *; if (*) { reveal f; } else { reveal f; } assert f(1) == 42;", true)]
  [InlineData("hide *; if (false) { reveal f; } assert f(1) == 42;", false)]
  [InlineData("hide *; if (*) { reveal f; return; } else { assert f(1) == 42; } assert f(2) == 42;", false, false)]
  [InlineData("if (*) { return; } else { hide *; } assert f(2) == 42;", false)]
  [InlineData("hide *; if (*) { reveal f; } else { return; } assert f(1) == 42;", true)]
  public async Task VisibilityMasks(string body, params bool[] proved) {
    await CheckVisibility(VisibilityDefinitions + "\nprocedure P() { " + body + " }", proved);
  }

  /// <summary>
  /// Joins of paths whose visibility differs (P8 M2), at the end of an if, at the label a goto jumps to and after a
  /// loop, and loops, whose head the pinned analysis reaches only from before the loop once the back edge is cut. Each
  /// obligation is proved (+) or not (-), under B3 and as a native isolated assertion. A check after a join sees what
  /// every incoming path reveals: a definition revealed on all of them is used, one hidden on any of them is not, even
  /// where the pinned analysis merges by a union and proves the check natively. B3 never proves what native Boogie
  /// fails. Each case ends with a reachable false assertion after the join, which must fail.
  /// </summary>
  [Theory]
  // If: revealed on both branches; g is revealed on one only.
  [InlineData("hide *; if (*) { reveal f; } else { reveal f; reveal g; } assert f(0) == 42; assert g(0) == 72; assert false;",
    "+--", "++-")]
  [InlineData("hide *; if (*) { reveal f; } assert f(0) == 42; assert false;", "--", "+-")]
  [InlineData("reveal *; if (*) { hide f; } else { hide g; } assert f(0) == 42; assert g(0) == 72; assert false;",
    "---", "++-")]
  [InlineData("hide *; if (*) { reveal f; } else { hide *; reveal f; reveal g; } assert f(0) == 42; assert g(0) == 72; assert false;",
    "+--", "++-")]
  // One branch reveals by default, the other hides by default.
  [InlineData("if (*) { } else { hide *; reveal g; } assert f(0) == 42; assert g(0) == 72; assert false;", "-+-", "++-")]
  [InlineData("if (*) { hide *; reveal g; } else { } assert f(0) == 42; assert g(0) == 72; assert false;", "-+-", "++-")]
  // Below the top of the stack: a pop after the join exposes the meet of the saved states.
  [InlineData("hide *; if (*) { reveal f; push; hide f; } else { push; } pop; assert f(0) == 42; assert false;", "--", "+-")]
  [InlineData("hide *; push; if (*) { reveal f; } else { reveal f; } assert f(0) == 42; pop; assert f(1) == 42; assert false;",
    "+--", "+--")]
  // Goto: the label is entered by falling through and by the jump.
  [InlineData("hide *; if (*) { reveal f; goto L; } reveal f; L: assert f(0) == 42; assert false;", "+-", "+-")]
  [InlineData("hide *; if (*) { goto L; } reveal f; L: assert f(0) == 42; assert false;", "--", "+-")]
  [InlineData("hide *; if (*) { reveal f; goto L; } assert f(0) == 42; L: assert false;", "--", "--")]
  [InlineData("hide *; if (*) { reveal f; goto L; } L: assert f(0) == 42; assert false;", "--", "+-")]
  // Loops: the body and the exit under the negated guard start from the state on entry.
  [InlineData("hide *; reveal f; while (*) { assert f(0) == 42; } assert f(1) == 42; assert false;", "++-", "++-")]
  [InlineData("hide *; reveal f; while (*) { hide f; } assert f(1) == 42; assert false;", "+-", "+-")]
  [InlineData("hide *; while (*) { reveal f; } assert f(1) == 42; assert false;", "--", "--")]
  [InlineData("var x: int; hide *; reveal f; x := 0; while (*) invariant f(x) == 42; { hide f; x := x + 1; } assert false;", "+--", "+--")]
  [InlineData("var x: int; hide *; reveal f; x := 0; while (*) invariant f(x) == 42; { hide f; reveal f; x := x + 1; } assert false;", "++-", "++-")]
  [InlineData("hide *; while (*) { if (*) { reveal f; } assert f(0) == 42; } assert false;", "--", "+-")]
  // A break joins the exit with what held at the break.
  [InlineData("hide *; reveal f; while (*) { if (*) { hide f; break; } } assert f(1) == 42; assert false;", "--", "+-")]
  [InlineData("hide *; reveal f; while (*) { if (*) { reveal g; break; } } assert f(1) == 42; assert g(1) == 72; assert false;",
    "+--", "++-")]
  [InlineData("hide *; while (true) { if (*) { reveal f; break; } else { reveal f; reveal g; break; } } assert f(1) == 42; assert g(1) == 72; assert false;",
    "+--", "++-")]
  [InlineData("hide *; while (*) { push; reveal f; assert f(0) == 42; pop; } assert f(1) == 42; assert false;", "+--", "+--")]
  public async Task VisibilityJoins(string body, string proved, string nativeProved) {
    await CheckVisibility(VisibilityDefinitions + "\nprocedure P() { " + body + " }",
      proved.Select(c => c == '+').ToArray(), nativeProved.Select(c => c == '+').ToArray());
  }

  /// <summary>
  /// The roots of a check after a join come from the paths that reach it: a symbol mentioned only in a loop body that
  /// every path leaves at the back edge, or only on a branch that returns, does not reach a hidden definition.
  /// </summary>
  [Theory]
  [InlineData("hide f; while (*) { assume g() > 0; } assert f() == 42; assert false;", "--")]
  [InlineData("hide f; while (*) { if (*) { assume g() > 0; break; } } assert f() == 42; assert false;", "+-")]
  [InlineData("hide f; if (*) { assume g() > 0; goto L; } L: assert f() == 42; assert false;", "+-")]
  [InlineData("hide f; if (*) { goto L; } assume g() > 0; L: assert f() == 42; assert false;", "+-")]
  public async Task VisibilityJoinRoots(string body, string proved) {
    const string declarations = "function f(): int; function g(): int uses { hideable axiom f() == 42; }";
    await CheckVisibilityUnderBothSelections(declarations + "\nprocedure P() { " + body + " }", Signs(proved));
  }

  [Theory]
  [InlineData("function f(x: int): int; hideable axiom (forall x: int :: { f(x) } f(x) == 42);",
    "hide *; assert f(0) == 42;", false)]
  [InlineData("function {:identity} f(x: int): int uses { hideable axiom (forall x: int :: { f(x) } f(x) == x); }",
    "assert f(0) == 0; hide *; assert f(1) == 1;", true, false)]
  [InlineData("function f(x: int): int { 42 }",
    "hide *; assert f(0) == 42; assert false;", true, false)]
  [InlineData("const c: int uses { hideable axiom c == 42; }",
    "hide *; assert c == 42; assert false;", true, false)]
  [InlineData("function f(x: int): int; function g(x: int): int; hideable axiom (forall x: int :: { f(x), g(x) } f(x) == g(x));",
    "hide *; reveal f; assert f(0) == g(0); reveal g; assert f(1) == g(1); assert false;", false, true, false)]
  [InlineData("function f(x: int): int; hideable axiom {:include_dep} f(0) == 42;",
    "if (*) { assert f(0) == 42; return; } hide *; assert f(0) == 42;", true, false)]
  [InlineData("function f(x: int): int; hideable axiom {:keep} f(0) == 42;",
    "hide *; assert f(0) == 42; assert false;", true, false)]
  [InlineData("function f(): int; hideable axiom f() == 42;",
    "assert f() == 42;", false)]
  [InlineData("function f<T>(x: T): T uses { hideable axiom (forall<T> x: T :: { f(x) } f(x) == x); }",
    "assert f(0) == 0; hide f; assert f(true);", true, false)]
  [InlineData("function f(): int; function g(): int uses { hideable axiom f() == 42; }",
    "hide f; assert f() == 42; assume g() > 0; assert false;", false, false)]
  [InlineData("function f(): int; function g(): int uses { hideable axiom f() == 42; }",
    "hide f; if (*) { assume g() > 0; return; } else { assert f() == 42; }", false)]
  [InlineData("function f(): int; function g(): int uses { hideable axiom f() == 42; }",
    "hide f; if (*) { assume g() > 0; } assert f() == 42; assert false;", true, false)]
  [InlineData("function f(): int; function g(): int uses { hideable axiom f() == 42; }",
    "hide f; if (false) { assume g() > 0; } assert f() == 42;", false)]
  [InlineData("function f(): int; function g(): int uses { hideable axiom f() == 42; }",
    "hide f; if (!false) { } else { assume g() > 0; } assert f() == 42;", false)]
  [InlineData("function g(): bool uses { hideable axiom g(); } function gate(): bool uses { axiom g() == gate(); }",
    "hide gate; assert gate(); assert false;", true, false)]
  public async Task VisibilityEdges(string declarations, string body, params bool[] proved) {
    await CheckVisibilityUnderBothSelections(declarations + "\nprocedure P() { " + body + " }", proved);
  }

  [Theory]
  [InlineData("hide *; if (*) { push; } assert f(0) == 42;", false)]
  [InlineData("hide *; if (*) { goto L; } push; L: assert f(0) == 42;", false)]
  [InlineData("if (*) { push; } assert f(0) == 42;", false)]
  [InlineData("hide *; pop; assert f(0) == 42;", true)]
  [InlineData("pop; assert f(0) == 42;", true)]
  public async Task VisibilityUnsupported(string body, bool popsRoot) {
    var text = VisibilityDefinitions + "\nprocedure P() { " + body + " }";
    var options = new Bpl.CommandLineOptions(TextWriter.Null, new Bpl.ConsolePrinter()) { Prune = true };
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Wildcard(program);
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    program.DeclarationDependencies = Bpl.Pruner.ComputeDeclarationDependencies(options, program);
    var blocks = Assert.Single(program.Implementations).Blocks;
    if (popsRoot) {
      var error = Assert.Throws<Exception>(() => Bpl.Pruner.GetLiveDeclarations(options, program, blocks));
      Assert.Equal("Unbalanced use of push and pop commands", error.Message);
    } else {
      Assert.Throws<InvalidOperationException>(() => Bpl.Pruner.GetLiveDeclarations(options, program, blocks));
    }
    var result = await Verify(text, true, prune: true);
    Assert.Contains(popsRoot ? "pops the root" : "different hide/reveal scope depths", result.Unsupported);
  }

  /// <summary>
  /// Without infeasible-edge pruning the pinned pruner keeps the edge out of a literal false arm, so it fails on
  /// the join of unequal depths. B3 keeps that arm too, and the result is unsupported, not verified.
  /// </summary>
  [Fact]
  public async Task VisibilityScopesTrackedWithoutInfeasibleEdgePruning() {
    var text = VisibilityDefinitions + "\nprocedure P() { if (false) { push; } assert f(0) == 42; }";
    var result = await Verify(text, true, prune: true, pruneInfeasibleEdges: false);
    Assert.Contains("different hide/reveal scope depths", result.Unsupported);
  }

  [Fact]
  public async Task VisibilityUnsupportedAtUnequalDepthLoopExit() {
    var program = VisibilityDefinitions + """
      procedure P() {
        hide *;
        while (*) {
          if (*) { push; break; }
        }
        assert f(0) == 42;
      }
      """;
    Assert.Contains("different hide/reveal scope depths", (await Verify(program, true, prune: true)).Unsupported);
  }

  [Theory]
  [InlineData("push; assert f(0) == 42; pop; assert f(1) == 42; assert false;")]
  [InlineData("if (*) { push; } else { push; } pop; assert f(0) == 42; assert f(1) == 42; assert false;")]
  [InlineData("if (false) { push; } assert f(0) == 42; assert f(1) == 42; assert false;")]
  public async Task VisibilityBalancedWithoutHideOrReveal(string body) {
    await CheckVisibility(VisibilityDefinitions + "\nprocedure P() { " + body + " }", [true, true, false]);
  }

  [Fact]
  public async Task VisibilityUnsupportedWithoutPruning() {
    var program = VisibilityDefinitions + "\nprocedure P() { hide *; assert f(0) == 42; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(program, "/prune:0"));
    Assert.Contains("pruning disabled", (await Verify(program, true, prune: false)).Unsupported);
  }

  [Fact]
  public async Task VisibilityUnsupportedWithoutInfeasibleEdgePruning() {
    const string text = """
      function f(): int;
      function g(): int uses { hideable axiom f() == 42; }
      procedure P() {
        hide f;
        if (false) { assume g() > 0; }
        assert f() == 42;
      }
      """;
    Assert.Equal(VerificationOutcome.Verified,
      await Native(text, "/prune:1", "/noPruneInfeasibleEdges", "/vcsSplitOnEveryAssert"));
    Assert.Contains("infeasible-edge pruning disabled",
      (await Verify(text, true, prune: true, pruneInfeasibleEdges: false)).Unsupported);
  }

  [Fact]
  public async Task VisibilityUnknownHiddenAttributeIsExplicit() {
    const string text = "function {:hidden} f(x: int): int { x }\nprocedure P() { assert f(0) == 0; }";
    Assert.Equal(VerificationOutcome.Verified, await Native(text));
    var obstacle = Assert.Single((await Verify(text, prune: true)).Obligations);
    Assert.Equal(Outcome.Unsupported, obstacle.Outcome);
    Assert.Contains("{:hidden}", obstacle.Reason);
  }

  [Fact]
  public async Task VisibilityDoesNotInlineIdentityFromRejectedAxiom() {
    const string text = """
      function {:identity} f(x: int): int uses {
        axiom {:hidden} (forall x: int :: { f(x) } f(x) == x);
      }
      procedure P() { assert f(0) == 0; }
      """;
    Assert.Equal(VerificationOutcome.Verified, await Native(text));
    Assert.Equal(Outcome.Failed, Assert.Single((await Verify(text, prune: true)).Obligations).Outcome);
  }

  [Fact]
  public async Task VisibilityIsolatedAcrossInterleavedQueries() {
    const string declaration = "function f(): int uses { hideable axiom f() == 42; }";
    var restricted = declaration + "\nprocedure P() { if (*) { assert f() == 42; return; } hide *; assert f() == 42; }";
    var permissive = declaration + "\nprocedure P() { hide *; reveal f; assert f() == 42; }";
    await Task.WhenAll(CheckVisibility(restricted, [true, false]), CheckVisibility(permissive, [true]));
    Assert.Equal([Outcome.Proved, Outcome.Failed], (await Verify(restricted, prune: true)).Obligations.Select(o => o.Outcome));
  }

  /// <summary>
  /// Issues 764 and 765: the shape of a datatype witness with a member invariant. Dafny gives the witness
  /// <c>W</c> a hideable definition and a ground type axiom, both in its <c>uses</c> block, and checks the
  /// witness against the invariant in an implementation that never mentions <c>W</c>. The native pruner leaves
  /// both axioms out there. Admitting the type axiom because it mentions <c>Is</c> and <c>TU</c>, which are in
  /// use, brings <c>W</c> into use and then its definition, and the check follows from the axioms it is meant
  /// to justify: with a witness that breaks the invariant, B3 proved <c>false</c>.
  /// </summary>
  [Fact]
  public async Task AWitnessCheckDoesNotAdmitTheWitnessAxioms() {
    const string declarations = """
      type Ty; type DT;
      function Is(d: DT, t: Ty): bool;
      const TU: Ty;
      function Inv(d: DT): bool;
      function MkU(n: int): DT;
      function N(d: DT): int;
      axiom (forall n: int :: {MkU(n)} N(MkU(n)) == n);
      axiom (forall d: DT :: {Inv(d)} Inv(d) <==> N(d) > 0);
      axiom (forall d: DT :: {Is(d, TU)} Is(d, TU) ==> Inv(d));
      function W(): DT uses { hideable axiom W() == MkU(0); axiom Is(W(), TU); }
      """;
    var check = declarations + "\nprocedure P(x: DT) requires Is(x, TU); { assert Inv(MkU(0)); }";
    Assert.Equal(VerificationOutcome.Failed, await Native(check, "/prune:1"));
    // B3 may report the check unknown rather than failed (no model-based instantiation); it must not prove it.
    Assert.NotEqual(Outcome.Proved, Assert.Single((await Verify(check, prune: true)).Obligations).Outcome);
    var lowered = WitnessLowering(check, legacyAxiomSelection: false);
    Assert.DoesNotContain("F.W()", lowered);
    // Control: the former selection admitted both axioms, and through them proved the check.
    var legacy = WitnessLowering(check, legacyAxiomSelection: true);
    Assert.Contains("axiom (F.W() == F.MkU(0))", legacy);
    Assert.Contains("axiom F.Is(F.W(), C.TU())", legacy);
    // Positive control: where the implementation reads the witness, both axioms are in use, natively and in B3.
    var reads = declarations + "\nprocedure P() { assert Inv(W()); }";
    Assert.Equal(VerificationOutcome.Verified, await Native(reads, "/prune:1"));
    Assert.Equal(Outcome.Proved, Assert.Single((await Verify(reads, prune: true)).Obligations).Outcome);
  }

  private static string WitnessLowering(string text, bool legacyAxiomSelection) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var lowering = new B3Lowering(program, Assert.Single(program.Implementations), prune: true,
      legacyAxiomSelection: legacyAxiomSelection);
    Assert.Null(lowering.Unsupported);
    var lowered = lowering.Lower(0);
    Assert.Null(lowered.Unsupported);
    return lowered.Program!.ReplaceLineEndings("\n");
  }

  /// <summary>
  /// Native visibility is decided per split, not per assertion (issue 760). The pinned pruner folds the states of all
  /// the assertions of a split with its merge, which keeps a state that reveals by default and drops what a hiding one
  /// reveals; the ensures are asserted once, after every path to the exit. B3 proves (+) or fails (-) each obligation
  /// as given, native Boogie with its default single split fails exactly the obligations marked - in
  /// <paramref name="defaultProved"/>, and with every assertion isolated those in <paramref name="nativeProved"/>.
  /// </summary>
  [Theory]
  // A later state that reveals by default and hides f hides f from the whole split, so the first assertion fails.
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; reveal *; hide f; assert g(0) == 72; }", "-+", "-+", "++")]
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; assert false; reveal *; hide f; assert g(0) == 72; }",
    "--+", "--+", "+-+")]
  // States that all hide by default are merged by a union: the replayed fold keeps f where the check's own state does.
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; hide f; assert f(1) == 42; assert false; }", "+--", "++-", "+--")]
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; assert g(1) == 72; }", "+-", "+-", "+-")]
  // States that all reveal by default are merged by an intersection of what they hide.
  [InlineData("procedure P() { hide f; assert g(0) == 72; reveal f; hide g; assert f(0) == 42; assert false; }", "++-", "++-", "++-")]
  // After a join of differing states B3's state is only a bound, so the fold is not replayed but bounded by the meet.
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; if (*) { reveal *; hide f; } assert g(0) == 72; }", "--", "-+", "++")]
  // The ensures after the join of the return paths: one path ends revealing by default with f hidden.
  [InlineData("procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; if (*) { r := f(0); return; } reveal *; hide f; r := 42; }",
    "-+", "-+", "++")]
  [InlineData("procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; assert f(0) == 42; r := 42; reveal *; hide f; }",
    "-+", "-+", "++")]
  // A path that a literal false ends, and the cut back edge of a loop, do not reach the exit block: Boogie removes the
  // edge again after it has made that block (with /removeEmptyBlocks, the default; see VisibilityCutPathsReachTheExit).
  [InlineData("procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; if (*) { reveal *; hide f; assume false; } r := f(0); }",
    "+", "+", "+")]
  [InlineData("procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; while (*) { reveal *; hide f; } r := f(0); }",
    "+", "+", "+")]
  [InlineData("procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; while (*) { reveal f; } r := f(0); }",
    "+", "+", "+")]
  // With no checked ensures, the exit block asserts nothing, and a path end shares nothing.
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; reveal *; hide f; }", "+", "+", "+")]
  [InlineData("procedure P() { hide *; reveal f; if (*) { reveal *; hide f; assume false; } assert f(0) == 42; }", "+", "+", "+")]
  // A split attribute: the fold is not replayed, and every check gets at most the meet over all of them.
  [InlineData("procedure P() { hide *; reveal f; assert f(0) == 42; hide f; assert {:split_here} g(1) == 72; }", "--", "+-", "+-")]
  [InlineData("procedure {:vcs_max_splits 2} P() { hide *; reveal f; assert f(0) == 42; hide f; assert g(1) == 72; }", "--", "+-", "+-")]
  public async Task VisibilitySplits(string procedure, string proved, string defaultProved, string nativeProved) {
    await CheckVisibility(VisibilityDefinitions + "\n" + procedure, Signs(proved), Signs(nativeProved),
      defaultProved: Signs(defaultProved));
  }

  /// <summary>
  /// Under split-on-every-assert (an option or <c>{:vcs_split_on_every_assert}</c>), each assertion is alone in its
  /// split, and so are the ensures after each return from the source. The ensures after the end of the body share a
  /// split with each other return that Boogie does not isolate.
  /// </summary>
  [Theory]
  [InlineData(false, "procedure {:vcs_split_on_every_assert} P() { hide *; reveal f; assert f(0) == 42; reveal *; hide f; assert g(0) == 72; assert false; }", "++-", "++-")]
  [InlineData(true, "procedure P() { hide *; reveal f; assert f(0) == 42; reveal *; hide f; assert g(0) == 72; assert false; }", "++-", "++-")]
  [InlineData(true, "procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; if (*) { r := f(0); return; } reveal *; hide f; r := 42; }", "++", "++")]
  [InlineData(true, "procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; if (*) { reveal *; hide f; assume false; } r := f(0); }", "+", "+")]
  [InlineData(true, "procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; while (*) { reveal *; hide f; } r := f(0); }", "+", "+")]
  // The end of the body is not isolated: B3 bounds its ensures by every return, though Boogie isolates the other one.
  [InlineData(true, "procedure P() returns (r: int) ensures r == 42; { hide *; reveal f; if (*) { reveal *; hide f; r := 42; return; } r := f(0); }", "+-", "++")]
  public async Task VisibilityIsolatedSplits(bool option, string procedure, string proved, string nativeProved) {
    await CheckVisibility(VisibilityDefinitions + "\n" + procedure, Signs(proved), Signs(nativeProved),
      splitOnEveryAssert: option);
  }

  /// <summary>
  /// Without <c>/removeEmptyBlocks</c>, a path that a literal false ends, or a cut back edge, goes on to the exit block,
  /// and its state joins the fold of the ensures.
  /// </summary>
  [Theory]
  [InlineData("if (*) { reveal *; hide f; assume false; }")]
  [InlineData("while (*) { reveal *; hide f; }")]
  public async Task VisibilityCutPathsReachTheExit(string statement) {
    var text = VisibilityDefinitions +
      $"\nprocedure P() returns (r: int) ensures r == 42; {{ hide *; reveal f; {statement} r := f(0); }}";
    Assert.Equal(VerificationOutcome.Failed, await Native(text, "/prune:1", "/removeEmptyBlocks:0"));
    Assert.Equal(VerificationOutcome.Verified, await Native(text, "/prune:1"));
    Assert.Equal(Outcome.Failed, Assert.Single((await Verify(text, prune: true, removeEmptyBlocks: false)).Obligations).Outcome);
    Assert.Equal(Outcome.Proved, Assert.Single((await Verify(text, prune: true)).Obligations).Outcome);
  }

  /// <summary>Cost-based splits of the options are not replayed: B3 bounds the fold by the meet.</summary>
  [Theory]
  [InlineData(2, 1)]
  [InlineData(1, 2)]
  public async Task VisibilitySplitOptionsBoundTheFold(int maxSplits, int maxKeepGoingSplits) {
    var text = VisibilityDefinitions +
      "\nprocedure P() { hide *; reveal f; assert f(0) == 42; hide f; assert g(1) == 72; }";
    Assert.Equal([true, false], (await Verify(text, prune: true)).Obligations.Select(o => o.Outcome == Outcome.Proved));
    Assert.Equal([false, false], (await Verify(text, prune: true, maxSplits: maxSplits, maxKeepGoingSplits: maxKeepGoingSplits))
      .Obligations.Select(o => o.Outcome == Outcome.Proved));
  }

  /// <summary>The opt-out uses the state at each check alone, as before issue 760.</summary>
  [Fact]
  public async Task VisibilityLegacyUsesTheStateAtEachCheck() {
    var text = VisibilityDefinitions +
      "\nprocedure P() { hide *; reveal f; assert f(0) == 42; reveal *; hide f; assert g(0) == 72; assert false; }";
    Assert.Equal([false, true, false], (await Verify(text, prune: true)).Obligations.Select(o => o.Outcome == Outcome.Proved));
    Assert.Equal([true, true, false],
      (await Verify(text, prune: true, legacyCheckVisibility: true)).Obligations.Select(o => o.Outcome == Outcome.Proved));
  }

  /// <summary>
  /// As <see cref="CheckVisibility"/>, and the same with the legacy axiom selection. There, only the visibility rules
  /// themselves keep out an axiom that no surviving path reaches; by default the reachability of declarations does too.
  /// </summary>
  private static async Task CheckVisibilityUnderBothSelections(string text, bool[] proved) {
    await CheckVisibility(text, proved);
    Assert.Equal(proved, (await Verify(text, prune: true, legacyAxiomSelection: true)).Obligations
      .Select(o => o.Outcome == Outcome.Proved));
  }

  private static bool[] Signs(string signs) => signs.Select(c => c == '+').ToArray();

  /// <summary>
  /// B3 proves exactly the obligations in <paramref name="proved"/>, and native Boogie, each assertion isolated, fails
  /// exactly at the others of <paramref name="nativeProved"/> (by default the same). B3 never proves one native fails,
  /// isolated or, unless B3 runs under split-on-every-assert, with its default splits; with
  /// <paramref name="defaultProved"/>, those fail exactly at its others.
  /// </summary>
  private static async Task CheckVisibility(string text, bool[] proved, bool[]? nativeProved = null,
    bool[]? defaultProved = null, bool splitOnEveryAssert = false) {
    nativeProved ??= proved;
    Assert.Equal(proved.Length, nativeProved.Length);
    Assert.All(proved.Zip(nativeProved), pair => Assert.True(!pair.First || pair.Second));
    var expected = nativeProved.All(value => value) ? VerificationOutcome.Verified : VerificationOutcome.Failed;
    var nativeFailures = new ConcurrentBag<(int Line, int Column)>();
    Assert.Equal(expected, await Native(text, error => nativeFailures.Add((error.Tok.line, error.Tok.col)),
      "/prune:1", "/vcsSplitOnEveryAssert"));
    var result = await Verify(text, prune: true, splitOnEveryAssert: splitOnEveryAssert);
    Assert.Equal(proved, result.Obligations.Select(obligation => obligation.Outcome == Outcome.Proved));
    Assert.All(result.Obligations, obligation =>
      Assert.Contains(obligation.Outcome, new[] { Outcome.Proved, Outcome.Failed, Outcome.Unknown }));
    Assert.Equal(Failures(nativeProved), nativeFailures.Order().ToArray());
    if (splitOnEveryAssert) { return; }
    var defaultFailures = new ConcurrentBag<(int Line, int Column)>();
    await Native(text, error => defaultFailures.Add((error.Tok.line, error.Tok.col)), "/prune:1");
    if (defaultProved != null) {
      Assert.Equal(proved.Length, defaultProved.Length);
      Assert.Equal(Failures(defaultProved), defaultFailures.Order().ToArray());
    }
    Assert.All(result.Obligations.Where(o => o.Outcome == Outcome.Proved),
      o => Assert.DoesNotContain((o.Obligation.Token.line, o.Obligation.Token.col), defaultFailures));

    (int, int)[] Failures(bool[] provedNatively) => result.Obligations.Where((_, index) => !provedNatively[index])
      .Select(o => (o.Obligation.Token.line, o.Obligation.Token.col)).Order().ToArray();
  }

  // Issue 788: a proven identity stays a function where a trigger needs it.

  /// <summary>
  /// As Dafny defines a recursive function <c>f(n) = if n == 0 then 0 else f(n - 1) + 1</c>: unrolled once per layer at
  /// any argument, and without spending a layer at a literal one.
  /// </summary>
  private const string LiteralAxioms =
    "type Layer; const Z: Layer; function S(ly: Layer): Layer;\n" +
    "function {:identity} Lit(x: int): int { x }\n" +
    "function f(ly: Layer, n: int): int;\n" +
    "axiom (forall ly: Layer, n: int :: { f(S(ly), n) } n >= 0 ==> f(S(ly), n) == (if n == 0 then 0 else f(ly, n - 1) + 1));\n" +
    "axiom (forall ly: Layer, n: int :: { f(S(ly), Lit(n)) } n >= 0 ==>\n" +
    "  f(S(ly), Lit(n)) == (if n == 0 then 0 else f(S(ly), Lit(n - 1)) + 1));\n";

  /// <summary>
  /// A call at a literal is computed. A wrong value is not proved, nor false once the literal axiom is instantiated.
  /// </summary>
  [Theory]
  [InlineData("assert f(S(Z), Lit(3)) == 3;", VerificationOutcome.Verified)]
  [InlineData("assert f(S(Z), Lit(6)) == 6;", VerificationOutcome.Verified)]
  [InlineData("assert f(S(Z), Lit(3)) == 2;", VerificationOutcome.Failed)]
  [InlineData("assume f(S(Z), Lit(3)) == 3; assert false;", VerificationOutcome.Failed)]
  public async Task ACallAtALiteralIsUnrolled(string body, VerificationOutcome expected) {
    var program = $"{LiteralAxioms}procedure Q(); implementation Q() {{ {body} }}";
    await Agree(program, expected);
    Assert.Equal(expected, (await Verify(program, prune: true)).Outcome);
    Assert.Equal(expected, (await Verify(program, prune: true, legacyAxiomSelection: true)).Outcome);
  }

  /// <summary>
  /// The literal axiom's trigger does not match a call at another argument, though the program applies the identity
  /// elsewhere. With the identity erased from the trigger it would, at every depth: the second assertion would hold.
  /// </summary>
  [Theory]
  [InlineData("assert f(S(Z), x) >= 1 || f(Z, x - 1) < 0;", VerificationOutcome.Verified)]
  [InlineData("assert f(S(Z), x) == f(S(Z), x - 3) + 3;", VerificationOutcome.Failed)]
  public async Task ACallAtAnotherArgumentIsUnrolledOncePerLayer(string body, VerificationOutcome expected) {
    var program = $"{LiteralAxioms}procedure Q(x: int); implementation Q(x: int) " +
                  $"{{ assume x >= 20 && f(S(Z), Lit(2)) == 2; {body} }}";
    await Agree(program, expected);
    Assert.Equal(expected, (await Verify(program, prune: true)).Outcome);
    Assert.Equal(expected, (await Verify(program, prune: true, legacyAxiomSelection: true)).Outcome);
  }

  /// <summary>
  /// The literal occurs only in the definition of another function. The identity is generic, and at bool its instance
  /// crosses the carrier. An axiom that moves one identity through another function needs both.
  /// </summary>
  [Theory]
  [InlineData("function g(x: int): int; axiom (forall x: int :: { g(x) } g(x) == f(S(Z), Lit(4)));", "g(x) == 4", "g(x) == 5")]
  [InlineData("function {:identity} Same<T>(x: T): T { x }\nfunction h(b: bool, n: int): int;\n" +
              "axiom (forall b: bool, n: int :: { h(Same(b), Lit(n)) } h(Same(b), Lit(n)) == (if n <= 0 then 7 else h(Same(!b), Lit(n - 1))));",
    "h(Same(true), Lit(3)) == 7", "h(Same(true), Lit(3)) == 8")]
  [InlineData("type Box; function Bx(x: int): Box; function {:identity} Same(b: Box): Box { b }\nfunction k(b: Box): int;\n" +
              "axiom (forall x: int :: { Bx(Lit(x)) } Bx(Lit(x)) == Same(Bx(x)));\naxiom (forall b: Box :: { k(Same(b)) } k(Same(b)) == 9);",
    "k(Bx(Lit(1))) + k(Same(Bx(2))) == 18", "k(Bx(Lit(1))) + k(Same(Bx(2))) == 17")]
  public async Task AnIdentityIsKeptWhereverATriggerNeedsIt(string declarations, string holds, string fails) {
    var program = $"{LiteralAxioms}{declarations}\nprocedure Q(x: int); implementation Q(x: int) {{ ";
    await Agree(program + $"assert {holds}; }}", VerificationOutcome.Verified);
    await Agree(program + $"assert {fails}; }}", VerificationOutcome.Failed);
    await Agree(program + $"assume {holds}; assert false; }}", VerificationOutcome.Failed);
  }

  /// <summary>
  /// The identity is erased where no trigger in use needs it, and where the only one that does belongs to an axiom that
  /// erasure makes a reflexive equation.
  /// </summary>
  [Fact]
  public void AnIdentityNoTriggerNeedsIsErased() {
    const string check = "procedure Q(x: int); implementation Q(x: int) {{ assert {0}; }}";
    Assert.DoesNotContain("F.Lit", Lowered(LiteralAxioms + string.Format(check, "Lit(x) == x")));
    Assert.DoesNotContain("F.Lit", Lowered("function {:identity} Lit(x: int): int { x }\nfunction b(x: int): int;\n" +
      "axiom (forall x: int :: { b(Lit(x)) } b(Lit(x)) == Lit(b(x)));\n" + string.Format(check, "b(Lit(x)) == b(x)")));
    var kept = Lowered(LiteralAxioms + string.Format(check, "f(S(Z), Lit(x)) == 0"));
    Assert.Contains("check (F.f(F.S(C.Z()), F.Lit(V.x)) == 0)", kept);
    Assert.Contains("pattern F.f(F.S(G.q0), F.Lit(G.q1))", kept);
  }

  /// <summary>Where an instance of the identity exceeds the bounds of specialization, it is erased, as before.</summary>
  [Fact]
  public async Task AnIdentityBeyondTheSpecializationBoundsIsErased() {
    // One deeper than Symbols.MaxTypeDepth.
    var deep = string.Concat(Enumerable.Repeat("[int]", 8)) + "int";
    var program = "function {:identity} Lit<T>(x: T): T { x }\n" + $"function h(m: {deep}): int;\n" +
                  $"axiom (forall m: {deep} :: {{ h(Lit(m)) }} h(Lit(m)) == 1);\n" +
                  $"procedure Q(m: {deep}); implementation Q(m: {deep}) {{ assert h(Lit(m)) == h(m); }}";
    await Agree(program, VerificationOutcome.Verified);
  }

  // Issue 789 (https://github.com/erniecohen/dafny/issues/789): calls of inline functions are expanded, as natively.

  /// <summary>A fact triggered by an inline read of one map, used at a read of a map stored to since.</summary>
  private static string InlineRead(string goal) => """
    type Heap = [int]int;
    function {:inline} read(h: Heap, i: int): int { h[i] }
    function {:inline} write(h: Heap, i: int, v: int): Heap { h[i := v] }
    procedure Q(); implementation Q() {
      var h: Heap;
      havoc h;
      assume (forall i: int :: { read(h, i) } read(h, i) == i + 10);
      h := write(h, 7, 1);
      assert GOAL;
    }
    """.Replace("GOAL", goal);

  [Theory]
  [InlineData("read(h, 3) == 13", VerificationOutcome.Verified)]
  [InlineData("read(h, 7) == 1", VerificationOutcome.Verified)]
  [InlineData("read(h, 3) == 14", VerificationOutcome.Failed)]
  [InlineData("read(h, 3) == 13 && false", VerificationOutcome.Failed)]
  public Task InlineFunctionsAreExpandedInTriggers(string goal, VerificationOutcome expected) =>
    Agree(InlineRead(goal), expected);

  private const string InlineDeclarations = """
    function f(int): int;
    function g(int): bool;
    function {:inline} above(y: int): bool { (forall x: int :: { f(x) } f(x) > y) }
    function {:inline} first(x: int, y: int): int { f(x) }
    function {:inline} swapped(y: int, x: int): int { first(x, y) - first(y, x) }
    function {:inline} both(x: int): bool { f(x) > 0 && g(x) }
    function {:inline} choice(x: int): int { if g(x) then f(x) else 0 }
    function {:inline} zero(x: int): bool { f(x) == 0 }
    function {:inline} nonzero(x: int): bool { 0 != f(x) }
    function {:inline} holds(x: int): bool { g(x) <==> true }
    function {:inline} positive(x: int): bool { f(x) > 0 }
    function {:inline} self(x: int): int { x }
    function {:inline} pick<T>(m: [int]T, i: int): T { m[i] }
    function {:inline} let2(x: int): int { (var y := x + 1; f(y) + y) }

    """;

  private static string InlineProgram(string assumption, string goal) => InlineDeclarations +
    $"procedure Q(m: [int]bool, n: [int]int); implementation Q(m: [int]bool, n: [int]int) {{ assume {assumption}; assert {goal}; }}";

  /// <summary>
  /// The body's own binders do not capture the arguments, nor the formals each other; expanded calls nest, at the
  /// types of each instance; and a body whose top is a comparison is a pattern, as natively.
  /// </summary>
  [Theory]
  [InlineData("(forall x: int :: { g(x) } g(x) ==> above(x))", "g(5) ==> f(1) > 5", "g(5) ==> f(1) > 6")]
  [InlineData("(forall x: int :: { f(x) } f(x) == x)", "(forall y: int, x: int :: swapped(x, y) == y - x)",
    "(forall y: int, x: int :: swapped(x, y) == x - y)")]
  [InlineData("(forall i: int :: { pick(m, i) } pick(m, i) == (pick(n, i) == i))", "m[3] ==> pick(n, 3) == 3",
    "m[3] ==> pick(n, 3) == 4")]
  [InlineData("(forall x: int :: { zero(x) } zero(x))", "f(4) == 0", "f(4) == 1")]
  [InlineData("(forall x: int :: { nonzero(x) } nonzero(x))", "f(4) != 0", "f(4) != 1")]
  [InlineData("(forall x: int :: { holds(x) } holds(x))", "g(4)", "!g(4)")]
  [InlineData("(forall x: int :: { first(x, x) } first(x, x) == x)", "f(4) == 4", "f(4) == 5")]
  [InlineData("(forall x: int :: { f(x) } let2(x) == f(x))", "f(3) == f(4) + 4", "f(3) == f(4) + 5")]
  public async Task InlineFunctionsAreExpandedWithoutCapture(string assumption, string goal, string wrong) {
    await Agree(InlineProgram(assumption, goal), VerificationOutcome.Verified);
    await Agree(InlineProgram(assumption, wrong), VerificationOutcome.Failed);
    await Agree(InlineProgram(assumption, $"({goal}) && false"), VerificationOutcome.Failed);
  }

  /// <summary>
  /// A pattern whose expansion the solver cannot match is dropped, and the solver infers one, as it does natively
  /// after a warning. (Native Boogie is not run where the pattern is a lone variable, which the solver rejects.)
  /// </summary>
  [Theory]
  [InlineData("(forall x: int :: { both(x) } both(x))", "f(4) > 0", "f(4) > 1", true)]
  [InlineData("(forall x: int :: { choice(x) } g(x) && choice(x) == x)", "f(4) == 4 || !g(4)", "f(4) == 5", true)]
  [InlineData("(forall x: int :: { self(x) } f(x) == x)", "f(4) == 4", "f(4) == 5", false)]
  [InlineData("(forall x: int, y: int :: { first(x, y) } f(x) == x && y == y)", "f(4) == 4", "f(4) == 5", false)]
  [InlineData("(forall x: int :: { above(x) } f(x) == x)", "f(4) == 4", "f(4) == 5", false)]
  public async Task IllegalExpandedPatternsAreDropped(string assumption, string goal, string wrong, bool native) {
    var outcomes = new[] { (goal, VerificationOutcome.Verified), (wrong, VerificationOutcome.Failed) };
    foreach (var (assertion, expected) in outcomes) {
      var text = InlineProgram(assumption, assertion);
      Assert.DoesNotContain(" pattern ", Lowered(text).Split('\n').Single(line => line.Contains("forall") && line.Contains("f(")));
      Assert.Equal(expected, (await Verify(text)).Outcome);
      if (native) { Assert.Equal(expected, await Native(text)); }
    }
  }

  /// <summary>The expansion leaves no trace of the function in the B3 program, and the comparison is stripped.</summary>
  [Fact]
  public void ExpandedPatternsAreThoseOfBoogie() {
    var zero = Lowered(InlineProgram("(forall x: int :: { zero(x) } zero(x))", "f(4) == 0"));
    Assert.Matches(@"pattern [^ (]*f[^ (]*\([^ ()]+\) \(", zero);
    Assert.DoesNotContain("zero", zero);
    var positive = Lowered(InlineProgram("(forall x: int :: { positive(x) } positive(x))", "f(4) > 0"));
    Assert.Matches(@"pattern \([^ (]*f[^ (]*\([^ ()]+\) > 0\) \(", positive);
  }

  /// <summary>
  /// An axiom that only mentions an inline function is still selected by the calls of it, and by nothing else: the
  /// native pruner sees the program before the expansion.
  /// </summary>
  [Theory]
  [InlineData("r(3) == 4", true)]
  [InlineData("r(3) == 5", false)]
  [InlineData("g(3) == 4", false)]
  [InlineData("r(3) == 4 && false", false)]
  public async Task ExpandedCallsSelectAxioms(string goal, bool proved) {
    var text = $$"""
      function g(int): int;
      function {:inline} r(x: int): int { g(x) }
      axiom (forall x: int :: { r(x) } r(x) == x + 1);
      procedure Q(); implementation Q() { assert {{goal}}; }
      """;
    var expected = proved ? VerificationOutcome.Verified : VerificationOutcome.Failed;
    Assert.Equal(expected, await Native(text, "/prune:1"));
    Assert.Equal(expected, (await Verify(text, prune: true)).Outcome);
    Assert.Equal(expected, (await Verify(text, prune: true, legacyAxiomSelection: true)).Outcome);
    Assert.Equal(expected, (await Verify(text, prune: true, legacyCheckVisibility: true)).Outcome);
  }

  /// <summary>
  /// So are the axioms over types, at the instances of the expanded calls: nothing else here is an instance at int.
  /// </summary>
  [Theory]
  [InlineData("r(3) && h(3)", true)]
  [InlineData("h(4)", false)]
  [InlineData("r(3) && false", false)]
  public async Task ExpandedCallsSelectTypeInstances(string goal, bool proved) {
    var text = $$"""
      function h(int): bool;
      function {:inline} r<T>(x: T): bool { h(3) }
      axiom (forall<T> x: T :: { r(x) } r(x));
      procedure Q(); implementation Q() { assert {{goal}}; }
      """;
    var expected = proved ? VerificationOutcome.Verified : VerificationOutcome.Failed;
    Assert.Equal(expected, await Native(text, "/prune:1"));
    Assert.Equal(expected, (await Verify(text, prune: true)).Outcome);
    Assert.Equal(expected, (await Verify(text, prune: true, legacyAxiomSelection: true)).Outcome);
  }

  /// <summary>
  /// A function whose expansion is too large, and a call whose arguments are, stay calls of a function with its
  /// definition as an axiom, so the program stays small. Boogie expands them, to about 2^17 nodes here.
  /// </summary>
  [Theory]
  [InlineData("x", "x", 16)] // the last function applied once
  [InlineData("7", "", 16)] // the same without parameters, so no argument is copied
  [InlineData("x", "d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(d0(x))))))))))))))))))", 0)]
  public async Task InlineExpansionIsBounded(string leaf, string argument, int depth) {
    var (formal, x) = argument == "" ? ("", "") : ("x: int", "x");
    var chain = $"function {{:inline}} d0({formal}): int {{ {leaf} + {leaf} }}\n" + string.Concat(Enumerable.Range(1, depth)
      .Select(i => $"function {{:inline}} d{i}({formal}): int {{ d{i - 1}({x}) + d{i - 1}({x}) }}\n"));
    var definition = depth == 0 ? "2 * E" : $"d{depth - 1}(E) + d{depth - 1}(E)";
    foreach (var (goal, expected) in new[] { ("true", VerificationOutcome.Verified), ("false", VerificationOutcome.Failed) }) {
      var text = chain + "procedure Q(x: int); implementation Q(x: int) { assert " +
        $"d{depth}({argument}) == {definition.Replace("E", argument)} && {goal}; }}";
      Assert.InRange(Lowered(text).Length, 0, 800_000);
      Assert.Equal(expected, (await Verify(text)).Outcome);
    }
  }

  /// <summary>
  /// Boogie rejects a cycle of inline functions, so the program is changed after that check. The functions on the
  /// cycle stay calls with defining axioms; one that only reaches the cycle is expanded.
  /// </summary>
  [Fact]
  public void InlineCyclesStayCalls() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.Equal(0, Bpl.Parser.Parse("""
      function {:inline} left(x: int): int { right(x) }
      function {:inline} right(x: int): int { x }
      function {:inline} outside(x: int): int { left(x) + 1 }
      procedure Q(x: int); implementation Q(x: int) { assert outside(x) == right(x) + 1; }
      """, "input.bpl", out var program));
    Assert.Equal(0, program.Resolve(options));
    Assert.Equal(0, program.Typecheck(options));
    var functions = program.Functions.ToDictionary(function => function.Name);
    var (left, right) = (functions["left"], functions["right"]);
    right.Body = new Bpl.NAryExpr(Bpl.Token.NoToken, new Bpl.FunctionCall(left),
      [new Bpl.IdentifierExpr(Bpl.Token.NoToken, right.InParams[0]) { Type = Bpl.Type.Int }]) {
      Type = Bpl.Type.Int, TypeParameters = ((Bpl.NAryExpr)left.Body).TypeParameters
    };
    var lowered = Lowering(program).Program!;
    Assert.Contains("left", lowered);
    Assert.Contains("right", lowered);
    Assert.DoesNotContain("outside", lowered);
  }

  /// <summary>
  /// Asserts that native Boogie and the B3 backend both reach <paramref name="expected"/>, B3 also with the paths of every
  /// obligation joined (issue 806).
  /// </summary>
  private static async Task Agree(string text, VerificationOutcome expected) {
    Assert.Equal(expected, await Native(text));
    Assert.Equal(expected, (await Verify(text)).Outcome);
    Assert.Equal(expected, (await Verify(text, joinThreshold: 0)).Outcome);
  }

  /// <summary>
  /// What native Boogie concludes about the program's one implementation, with its default options but Dafny's
  /// type encoding, the pinned Z3, and the program prepared as Dafny's native route prepares it.
  /// </summary>
  private static Task<VerificationOutcome> Native(string text, params string[] arguments) =>
    Native(text, null, arguments);

  private static async Task<VerificationOutcome> Native(string text, VCGeneration.ErrorReporterDelegate? report,
    params string[] arguments) {
    var options = new Bpl.CommandLineOptions(TextWriter.Null, new Bpl.ConsolePrinter());
    // Dafny's own type encoding (see ThePinnedTypeEncodingIsArguments), not Boogie's default, whose maps are
    // extensional arrays.
    Assert.True(options.Parse([$"/proverOpt:PROVER_PATH={Z3}", "/typeEncoding:a", .. arguments]));
    Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var program));
    BeyondTheParser(program);
    using var engine = Bpl.ExecutionEngine.CreateWithoutSharedCache(options);
    Assert.Equal(Bpl.PipelineOutcome.ResolvedAndTypeChecked, engine.ResolveAndTypecheck(program, "input.bpl", out _));
    // As Dafny's native route prepares the program (BoogieProgramVerificationBackend), dead locals removed first.
    engine.EliminateDeadVariables(program);
    engine.CollectModifies(program);
    engine.CoalesceBlocks(program);
    engine.Inline(program);
    var statistics = new Bpl.PipelineStatistics();
    Assert.Equal(Bpl.PipelineOutcome.VerificationCompleted,
      await engine.InferAndVerify(TextWriter.Null, program, statistics, "native", report));
    return statistics switch {
      { ErrorCount: > 0 } => VerificationOutcome.Failed,
      { VerifiedCount: 1, InconclusiveCount: 0, TimeoutCount: 0, OutOfResourceCount: 0, OutOfMemoryCount: 0,
        SolverExceptionCount: 0 } => VerificationOutcome.Verified,
      _ => VerificationOutcome.Inconclusive
    };
  }

  // Match Native's raw Boogie default. Tests of declaration visibility enable pruning explicitly.
  private static async Task<B3VerificationResult> Verify(string text, bool wholeImplementationMayBeUnsupported = false,
    bool freeVarLambdaLifting = false, bool prune = false, bool pruneInfeasibleEdges = true,
    bool splitOnEveryAssert = false, bool legacyCheckVisibility = false, bool removeEmptyBlocks = true,
    int maxSplits = 1, int maxKeepGoingSplits = 1, bool legacyAxiomSelection = false, int joinThreshold = -1) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null) {
      FreeVarLambdaLifting = freeVarLambdaLifting,
      Prune = prune,
      PruneInfeasibleEdges = pruneInfeasibleEdges,
      VcsSplitOnEveryAssert = splitOnEveryAssert,
      RemoveEmptyBlocks = removeEmptyBlocks,
      VcsMaxSplits = maxSplits,
      VcsMaxKeepGoingSplits = maxKeepGoingSplits,
      TimeLimit = 60
    };
    options.Set(VerificationBackendOptions.LegacyB3CheckVisibility, legacyCheckVisibility);
    options.Set(VerificationBackendOptions.LegacyB3AxiomSelection, legacyAxiomSelection);
    options.Set(VerificationBackendOptions.B3JoinThreshold, joinThreshold);
    // Boogie's parser and type checker recurse over the nesting too; give them room for deep test programs.
    var program = await DeepStack.RunAsync(() => {
      Assert.Equal(0, Bpl.Parser.Parse(text, "input.bpl", out var parsed));
      BeyondTheParser(parsed);
      Assert.Equal(0, parsed.Resolve(options));
      Assert.Equal(0, parsed.Typecheck(options));
      return parsed;
    }, 256 << 20);
    var configuration = new B3Configuration(new WorkerCommand(Dotnet,
      [Path.Combine(AppContext.BaseDirectory, "DafnyB3.Worker.dll"), "--protocol-v2", "--solver", Z3]));
    var implementation = Assert.Single(B3VerificationBackend.SelectedImplementations(options, program));
    var result = await new B3VerificationWork(options, configuration, program, implementation)
      .RunAsync(CancellationToken.None);
    if (!wholeImplementationMayBeUnsupported) { Assert.Null(result.Unsupported); }
    return result;
  }

  /// <summary>What Dafny builds and the pinned Boogie's parser does not accept, made before resolution.</summary>
  private static void BeyondTheParser(Bpl.Program program) {
    Wildcard(program);
    // Only axioms and the commands: the visitor cannot visit an implementation that is not resolved.
    var emptyBinders = new EmptyBinders();
    foreach (var axiom in program.Axioms) { emptyBinders.Visit(axiom); }
    foreach (var command in program.Implementations.SelectMany(i => i.StructuredStmts.BigBlocks).SelectMany(b => b.simpleCmds)
               .Where(command => command is Bpl.PredicateCmd)) {
      emptyBinders.Visit(command);
    }
  }

  // Issue 792 (https://github.com/erniecohen/dafny/issues/792): a quantifier's weight.

  private const string WeightedDeclarations = "function f(x: int): int;\nfunction g(x: int): int;\n" +
                                              "function p(x: int): bool;\nfunction q(x: int, y: int): int;\n";

  /// <summary>
  /// At weight 100 the solver never instantiates a quantifier, and at the default weight it does. So the verdict shows
  /// whether each quantifier has its own weight: <c>{W}</c> is the attribute, on the quantifier that the assertion
  /// needs or on another one. An instance that contradicts the goal by itself is made at any weight, so the assertions
  /// follow from an instance only by arithmetic. <c>assert false</c> fails.
  /// </summary>
  public static TheoryData<string, bool, string> Weighted => new() {
    { "axiom", true, "axiom (forall x: int :: {W} {f(x)} f(x) > x);\nprocedure Q(); implementation Q() { assert f(1) >= 1; }" },
    { "another axiom", false, "axiom (forall x: int :: {f(x)} f(x) > x);\naxiom (forall x: int :: {W} {g(x)} g(x) > x);\n" +
      "procedure Q(); implementation Q() { assert f(1) >= 1 || g(1) < 0; }" },
    { "function body", true, "function {W} h(x: int): int { x + 1 }\nprocedure Q(); implementation Q() { assert h(1) >= 1; }" },
    { "axiom over types", true, "function u<T>(x: T): int; axiom (forall<T> x: T :: {W} {u(x)} u(x) > 3);\nprocedure Q(); implementation Q() { assert u(1) >= 3; }" },
    { "inner", true, "axiom (forall x: int :: {p(x)} p(x) ==> (forall y: int :: {W} {q(x, y)} q(x, y) > y));\n" +
      "procedure Q(); implementation Q() { assume p(1); assert q(1, 2) >= 2; }" },
    { "outer", true, "axiom (forall x: int :: {W} {p(x)} p(x) ==> (forall y: int :: {q(x, y)} q(x, y) > y));\n" +
      "procedure Q(); implementation Q() { assume p(1); assert q(1, 2) >= 2; }" },
    { "directly inside", true, "axiom (forall x: int :: {p(x)} (forall y: int :: {W} {q(x, y)} q(x, y) > y));\n" +
      "procedure Q(); implementation Q() { assume p(1); assert q(1, 2) >= 2; }" },
    { "directly outside", true, "axiom (forall x: int :: {W} {p(x)} (forall y: int :: {q(x, y)} q(x, y) > y));\n" +
      "procedure Q(); implementation Q() { assume p(1); assert q(1, 2) >= 2; }" },
    { "inner of another", false, "axiom (forall x: int :: {p(x)} p(x) ==> f(x) > x && (forall y: int :: {W} {q(x, y)} q(x, y) > y));\n" +
      "procedure Q(); implementation Q() { assume p(1); assert f(1) >= 1; }" },
    { "assumption", true, "procedure Q(); implementation Q() { assume (forall x: int :: {W} {f(x)} f(x) > x); assert f(1) >= 1; }" },
    { "exists", true, "procedure Q(); implementation Q() { assume f(1) > 2; assert (exists x: int :: {W} {f(x)} f(x) > x); }" },
    { "quantifier in a lambda", false, "procedure Q(x: int); implementation Q(x: int) { var b: [int]bool; " +
      "b := (lambda y: int :: y > x || (forall w: int :: {W} {f(w)} f(w) > y)); assert b[x + 1]; }" },
  };

  private static string Weigh(string template, string attribute) =>
    WeightedDeclarations + template.Replace("{W} ", attribute);

  [Theory]
  [MemberData(nameof(Weighted))]
  public async Task EachQuantifierHasItsOwnWeight(string row, bool needed, string template) {
    Assert.NotNull(row);
    var expected = needed ? VerificationOutcome.Failed : VerificationOutcome.Verified;
    await Agree(Weigh(template, "{:weight 100} "), expected);
    foreach (var attribute in new[] { "", "{:weight 1} ", "{:weight 0} ", "{:weight 3} " }) {
      await Agree(Weigh(template, attribute), VerificationOutcome.Verified);
    }
    var vacuity = System.Text.RegularExpressions.Regex.Replace(template, "assert .*;", "$0 assert false;");
    Assert.NotEqual(template, vacuity);
    await Agree(Weigh(vacuity, "{:weight 3} "), VerificationOutcome.Failed);
    // The text differs from the unweighted program's in the weight alone, and only where it is not the default.
    var plain = Lowered(Weigh(template, ""));
    Assert.DoesNotContain(" weight ", plain);
    Assert.Equal(plain, Lowered(Weigh(template, "{:weight 1} ")));
    foreach (var weight in new[] { 0, 3, 100 }) {
      var weighted = Lowered(Weigh(template, $"{{:weight {weight}}} "));
      Assert.Contains($" weight {weight} ", weighted);
      Assert.Equal(plain, weighted.Replace($" weight {weight} ", " "));
    }
  }

  /// <summary>
  /// Boogie reads the first <c>{:weight}</c> with one argument, and only a literal. A negative number is no literal.
  /// The solver accepts no weight above 32 bits; Boogie cannot read one above 31, so it has no native verdict.
  /// </summary>
  [Theory]
  [InlineData("{:weight 5} {:weight 100}", " weight 5")]
  [InlineData("{:weight 5, 6} {:weight 7}", " weight 7")]
  [InlineData("{:weight \"5\"} {:weight 7}", " weight 7")]
  [InlineData("{:weight}", "")]
  [InlineData("{:weight 2 + 3}", "")]
  [InlineData("{:weight -5}", "")]
  [InlineData("{:weight 2147483647}", " weight 2147483647")]
  [InlineData("{:weight 2147483648}", "", false)]
  [InlineData("{:weight 18446744073709551616}", "", false)]
  public async Task AWeightIsReadAsNatively(string attributes, string expected, bool native = true) {
    var program = $"{WeightedDeclarations}axiom (forall x: int :: {attributes} {{f(x)}} f(x) > x);\n" +
                  "procedure Q(); implementation Q() { assert f(1) >= 1; }";
    Assert.Contains($"(forall G.q0: int{expected} pattern F.f(G.q0) ", Lowered(program));
    var verdict = expected.Contains("2147483647") ? VerificationOutcome.Failed : VerificationOutcome.Verified;
    if (native) {
      await Agree(program, verdict);
    } else {
      Assert.Equal(verdict, (await Verify(program)).Outcome);
    }
  }

  /// <summary>
  /// Boogie's default lambda lifting makes the literal of a lambda's weight a parameter of the lifted function, like any
  /// other literal, so the weight is lost. Lifting over the free variables keeps it. A quantifier inside keeps its own.
  /// </summary>
  [Fact]
  public async Task ALambdasWeightIsReadAsNatively() {
    static string Program(string first, string second, string more = "") =>
      "procedure Q(x: int); implementation Q(x: int) { var b, c: [int]int; " +
      $"b := (lambda y: int :: {first} y + x); c := (lambda y: int :: {second} y - x); assert b[2] >= x + 1; {more} }}";
    const string heavy = "{:weight 100}";
    var plain = Program("", "");
    foreach (var (text, freeVariables) in new[] {
               (plain, VerificationOutcome.Verified), (Program(heavy, ""), VerificationOutcome.Failed),
               (Program("", heavy), VerificationOutcome.Verified), (Program("{:weight 3}", ""), VerificationOutcome.Verified),
               (Program("{:weight 3}", "", "assert false;"), VerificationOutcome.Failed)
             }) {
      await Agree(text, text.Contains("false") ? VerificationOutcome.Failed : VerificationOutcome.Verified);
      Assert.DoesNotContain(" weight ", Lowered(text));
      Assert.Equal(freeVariables, await Native(text, "/freeVarLambdaLifting"));
      Assert.Equal(freeVariables, (await Verify(text, freeVarLambdaLifting: true)).Outcome);
    }
    var lowered = Lowered(Program(heavy, ""), shareLambdaTemplates: false);
    Assert.Single(System.Text.RegularExpressions.Regex.Matches(lowered, " weight 100 "));
    Assert.Equal(Lowered(plain, shareLambdaTemplates: false), lowered.Replace(" weight 100 ", " "));
  }

  /// <summary>
  /// Dafny's axiom for a function at a literal has weight 3. Without it, a function with two recursive calls is unrolled
  /// at every subset of depths where the program equates its argument with a literal, and the search does not end.
  /// </summary>
  [Fact]
  public void DafnysLiteralWeightIsKept() {
    var lowered = Lowered($"{LiteralAxioms.Replace("{ f(S(ly), Lit(n)) }", "{:weight 3} { f(S(ly), Lit(n)) }")}" +
                          "procedure Q(); implementation Q() { assert f(S(Z), Lit(3)) == 3; }");
    Assert.Matches(@"\(forall G\.q\d+: \S+, G\.q\d+: int weight 3 pattern F\.f\(F\.S\(G\.q\d+\), F\.Lit\(", lowered);
    Assert.Single(System.Text.RegularExpressions.Regex.Matches(lowered, " weight "));
  }

  // Issue 793 (https://github.com/erniecohen/dafny/issues/793): B3 explores every path through a program, also after
  // its last check, so the lowering leaves out what no check follows.

  /// <summary>Emitted bodies, and what is left of them. A line's block structure is all that matters, so none is indented.</summary>
  public static TheoryData<string, string, string> DeadCode => new() {
    { "after the check", "a; check c; b; if g {; d; } else {; }", "a; check c" },
    { "no check", "a; if g {; b; } else {; }", "" },
    { "after the check in an arm", "if g {; check c; b; } else {; d; }; e", "if g {; check c; } else {; }" },
    { "the arm before the check's", "if g {; d; } else {; b; check c; }; e", "if g {; } else {; b; check c; }" },
    { "an arm that returns", "if g {; d; return; } else {; b; }; check c", "if g {; return; } else {; b; }; check c" },
    { "arms that fall through", "choose {; a; } or {; b; } or {; d; }; check c", "choose {; a; } or {; b; } or {; d; }; check c" },
    { "a middle arm", "choose {; a; } or {; b; return; } or {; d; }; check c", "choose {; a; } or {; return; } or {; d; }; check c" },
    { "a nested arm that returns", "if g {; if h {; d; } else {; }; return; } else {; }; check c", "if g {; return; } else {; }; check c" },
    { "an exit to the check", "L: {; a; exit L; b; }; check c", "L: {; a; exit L; }; check c" },
    { "an exit past the check", "L: {; if g {; a; exit L; } else {; }; check c; }; b", "L: {; if g {; return; } else {; }; check c; }" },
    { "an exit from two blocks", "L: {; M: {; if g {; a; exit L; } else {; exit M; }; }; b; check c; }; d",
      "L: {; M: {; if g {; return; } else {; exit M; }; }; b; check c; }" },
    { "a block that only returns", "if g {; L: {; a; return; }; b; } else {; }; check c", "if g {; return; } else {; }; check c" },
    { "a check that is not reached", "a; return; check c", "" },
    { "two checks", "a; check c; b; check d; e", "a; check c; b; check d" },
    { "a return path marker", "G.returnpath0: {}; check c; G.returnpath1: {}", "G.returnpath0: {}; check c" },
  };

  [Theory]
  [MemberData(nameof(DeadCode))]
  public void WhatNoCheckFollowsIsLeftOut(string row, string body, string expected) {
    Assert.NotNull(row);
    Assert.Equal(expected, string.Join("; ", B3DeadCode.Remove(body.Split("; "), new HashSet<int>())));
  }

  /// <summary>As above, with the lines that open an arm no path can enter.</summary>
  [Theory]
  [InlineData("if t {; a; } else {; b; }; check c", new[] { 2 }, "if t {; a; } else {; return; }; check c")]
  [InlineData("if f {; a; } else {; b; }; check c", new[] { 0 }, "if f {; return; } else {; b; }; check c")]
  [InlineData("if t {; check c; } else {; b; }; d", new[] { 2 }, "if t {; check c; } else {; }")]
  [InlineData("if t {; a; } else {; check c; }", new[] { 2 }, "if t {; } else {; check c; }")]
  [InlineData("if t {; a; return; } else {; }; b; check c", new[] { 3 }, "if t {; return; } else {; }; b; check c")]
  [InlineData("if t {; if f {; a; } else {; b; }; } else {; }; check c", new[] { 1, 6 },
    "if t {; if f {; return; } else {; b; }; } else {; return; }; check c")]
  public void AnArmThatNoPathEntersIsLeftOut(string body, int[] infeasible, string expected) {
    Assert.Equal(expected, string.Join("; ", B3DeadCode.Remove(body.Split("; "), infeasible.ToHashSet())));
  }

  /// <summary>
  /// The paths through an emitted body, as B3 explores them (<c>Process</c> in ThirdParty/B3/src/Verifier/Verifier.dfy):
  /// how many there are, and what leads to each check, in order. That is all the solver is sent.
  /// </summary>
  private static (int Count, List<string> Goals) Paths(IReadOnlyList<string> body) {
    var lines = body.Select(line => line.Trim()).ToList();
    var end = new Dictionary<int, int>(); // each line that opens or divides a block, to the line that closes it
    var arms = new Dictionary<int, List<int>>(); // each line that opens a block, with those that divide it
    var labels = new Dictionary<string, int>();
    var open = new Stack<int>();
    for (var i = 0; i < lines.Count; i++) {
      if (lines[i] == "}") {
        foreach (var arm in arms[open.Pop()]) { end[arm] = i; }
      } else if (lines[i].StartsWith('}')) {
        arms[open.Peek()].Add(i);
      } else if (lines[i].EndsWith('{')) {
        open.Push(i);
        arms[i] = [i];
        if (lines[i].EndsWith(": {")) { labels[lines[i][..^3]] = i; }
      }
    }
    Assert.Empty(open);
    var goals = new List<string>();
    var count = 0;

    void Walk(int i, string trace) {
      for (; i < lines.Count && lines[i] != "return"; i++) {
        var line = lines[i];
        if (line.StartsWith("exit ")) {
          i = end[labels[line[5..]]];
        } else if (line.StartsWith("} ")) {
          i = end[i];
        } else if (line.EndsWith('{') && !line.EndsWith(": {")) {
          foreach (var arm in arms[i]) { Walk(arm + 1, $"{trace}; {lines[i]} {arms[i].IndexOf(arm)}"); }
          return;
        } else if (line != "}" && !line.EndsWith(": {")) {
          trace += "; " + line;
          if (line.StartsWith("check ")) { goals.Add(trace); }
        }
      }
      count++;
    }

    Walk(0, "");
    return (count, goals);
  }

  /// <summary>
  /// Over generated bodies: the same goals, in the same order, but for those through an arm no path can enter where
  /// there are others, and never more paths.
  /// </summary>
  [Fact]
  public void LeavingOutDeadCodeKeepsEveryGoal() {
    var random = new Random(793);
    var next = 0;
    var (withGoals, shorter, pruned, allKept) = (0, 0, 0, 0);

    void List(List<string> body, List<string> labels, int depth) {
      for (var n = random.Next(4); n > 0; n--) {
        switch (random.Next(depth == 0 ? 4 : 7)) {
          case 0 or 1:
            body.Add($"s{next++}");
            break;
          case 2:
            body.Add($"check c{next++}");
            break;
          case 3:
            body.Add(labels.Count == 0 || random.Next(3) == 0 ? "return" : "exit " + labels[random.Next(labels.Count)]);
            break;
          case 4:
            var label = $"L{next++}";
            body.Add(label + ": {");
            List(body, [.. labels, label], depth - 1);
            body.Add("}");
            break;
          case 5:
            body.Add($"if g{next++} {{");
            List(body, labels, depth - 1);
            body.Add("} else {");
            List(body, labels, depth - 1);
            body.Add("}");
            break;
          default:
            body.Add("choose {");
            for (var more = random.Next(3); more > 0; more--) {
              List(body, labels, depth - 1);
              body.Add("} or {");
            }
            List(body, labels, depth - 1);
            body.Add("}");
            break;
        }
      }
    }

    for (var i = 0; i < 5000; i++) {
      var body = new List<string>();
      List(body, [], 3);
      var infeasible = new HashSet<int>();
      var excluded = new List<string>(); // as a trace shows the arm
      if (i % 2 == 0) {
        var open = new Stack<(int Line, bool Then)>();
        for (var line = 0; line < body.Count; line++) {
          if (body[line] == "}") {
            open.Pop();
          } else if (body[line].StartsWith("} else")) {
            if (open.Peek() is (var opener, false)) {
              infeasible.Add(line);
              excluded.Add($"{body[opener]} 1;");
            }
          } else if (!body[line].StartsWith('}') && body[line].EndsWith('{')) {
            var then = random.Next(2) == 0;
            open.Push((line, then));
            if (then && body[line].StartsWith("if ")) {
              infeasible.Add(line);
              excluded.Add($"{body[line]} 0;");
            }
          }
        }
      }
      var left = B3DeadCode.Remove(body, infeasible);
      var (before, after) = (Paths(body), Paths(left));
      var goals = before.Goals.Where(goal => !excluded.Any(goal.Contains)).ToList();
      if (goals.Count != before.Goals.Count) { (goals.Count != 0 ? ref pruned : ref allKept)++; }
      Assert.Equal(goals.Count != 0 ? goals : before.Goals, after.Goals);
      Assert.True(after.Count <= before.Count, string.Join("; ", body));
      if (infeasible.Count == 0) { Assert.Equal(left, B3DeadCode.Remove(left, infeasible)); }
      if (before.Goals.Count != 0) { withGoals++; }
      if (after.Count < before.Count) { shorter++; }
    }
    // The bodies are not trivial.
    Assert.True(withGoals > 1000 && shorter > 500 && pruned > 100 && allKept > 100,
      $"{withGoals} with goals, {shorter} with fewer paths, {pruned} with fewer goals, {allKept} with only infeasible ones");
  }

  private static string Branches(int n) =>
    string.Concat(Enumerable.Repeat("havoc b; if (b) { y := y + 1; } else { y := y + 2; }\n", n));

  private static (int Count, List<string> Goals) PathsOf(string program, int joinThreshold = -1) {
    var lines = Lowered(program, joinThreshold: joinThreshold).TrimEnd('\n').Split('\n').ToList();
    return Paths(lines[(lines.IndexOf("procedure Obligation() {") + 1)..^1]);
  }

  /// <summary>The number of paths does not grow with the code after the check. With what precedes it, it still does.</summary>
  [Fact]
  public async Task CodeAfterTheCheckAddsNoPaths() {
    static string Program(int before, string condition, int after) =>
      "procedure P(x: int); implementation P(x: int) { var b: bool; var y: int;\n" +
      $"assume x > 0; {Branches(before)}assert {condition};\n{Branches(after)}}}";
    foreach (var after in new[] { 0, 1, 10, 40 }) {
      Assert.Equal(1, PathsOf(Program(0, Positive, after)).Count);
      var (count, goals) = PathsOf(Program(3, Positive, after));
      Assert.Equal(8, count);
      Assert.Equal(8, goals.Count);
    }
    // B3 would not finish 2^40 paths.
    await Agree(Program(1, Positive, 40), VerificationOutcome.Verified);
    await Agree(Program(1, Negative, 40), VerificationOutcome.Failed);
    await Agree(Program(1, "false", 40), VerificationOutcome.Failed);
  }

  /// <summary>
  /// Dafny's well-formedness checks leave conditionals on constants before a check. The arm the constant excludes adds a
  /// path that ends there, not a goal for each path through the rest.
  /// </summary>
  [Theory]
  [InlineData("true", 0)]
  [InlineData("!true", 1)]
  [InlineData("false || true", 0)]
  [InlineData("!(true || b)", 1)]
  [InlineData("b || true", 0)]
  [InlineData("false && b", 1)]
  [InlineData("b && !true", 1)]
  [InlineData("false ==> b", 0)]
  [InlineData("b ==> true", 0)]
  [InlineData("true ==> false", 1)]
  [InlineData("Same(false)", 1)]
  [InlineData("b", null)]
  [InlineData("b || false", null)]
  [InlineData("b && true", null)]
  [InlineData("true ==> b", null)]
  [InlineData("Other(false)", null)]
  public async Task AnArmExcludedByAConstantAddsNoGoals(string guard, int? taken) {
    string Program(string condition, int repeat) =>
      "function {:identity} Same<T>(x: T): T { x } function {:identity} Other(b: bool): bool;\n" +
      "procedure P(x: int, b: bool); implementation P(x: int, b: bool) { var y: int;\nassume x > 0; y := x;\n" +
      string.Concat(Enumerable.Repeat($"if ({guard}) {{ y := y + 1; }} else {{ y := y + 2; }}\n", repeat)) +
      $"assert {condition}; }}";
    var (count, goals) = PathsOf(Program("y > 0", 5));
    Assert.Equal(taken == null ? 32 : 1, goals.Count);
    Assert.Equal(taken == null ? 32 : 6, count);
    if (taken is { } arm) { Assert.Contains($"{{ {arm};", goals[0]); Assert.DoesNotContain($"{{ {1 - arm};", goals[0]); }
    await Agree(Program("y > x", 3), VerificationOutcome.Verified);
    await Agree(Program("y > x + 6", 3), VerificationOutcome.Failed);
    await Agree(Program("false", 3), VerificationOutcome.Failed);
    if (taken is { } only) {
      // An open condition among the constants still takes both of its arms, and only those.
      Assert.Equal(2, PathsOf(Program("y > 0", 5).Replace("y := x;\n", "y := x; if (b) { y := y + 0; }\n")).Goals.Count);
      await Agree(Program($"y == x + {3 * (only + 1)}", 3), VerificationOutcome.Verified);
      await Agree(Program($"y == x + {3 * (2 - only)}", 3), VerificationOutcome.Failed);
      // Twenty of these gave 2^20 goals.
      await Agree(Program("y > x", 20), VerificationOutcome.Verified);
    }
  }

  /// <summary>A constant excludes the body of a loop or the exit under its guard, and the other one stays.</summary>
  [Theory]
  [InlineData("b", 2, true)]
  [InlineData("!true || false", 1, true)]
  [InlineData("b || true", 1, false)]
  public async Task ALoopArmExcludedByAConstantAddsNoGoals(string guard, int goals, bool exits) {
    string Program(string condition) =>
      "procedure P(b: bool, c: bool); implementation P(b: bool, c: bool) { var y: int;\ny := 1;\n" +
      $"while ({guard}) {{ if (c) {{ y := 2; break; }} }}\nassert {condition}; }}";
    Assert.Equal(goals, PathsOf(Program("y > 0")).Goals.Count);
    await Agree(Program("y > 0"), VerificationOutcome.Verified);
    await Agree(Program("y > 2"), VerificationOutcome.Failed);
    await Agree(Program("false"), VerificationOutcome.Failed);
    if (goals == 1) {
      await Agree(Program(exits ? "y == 1" : "y == 2"), VerificationOutcome.Verified);
      await Agree(Program(exits ? "y == 2" : "y == 1"), VerificationOutcome.Failed);
    }
  }

  /// <summary>Where every path to a check is excluded, the check holds, as natively. It keeps its goals: no goal is no proof.</summary>
  [Theory]
  [InlineData("if (!true) { assert false; }", VerificationOutcome.Verified)]
  [InlineData("if (true || b) { return; } assert false;", VerificationOutcome.Verified)]
  [InlineData("if (true || b) { } else { assert false; }", VerificationOutcome.Verified)]
  [InlineData("while (!true) { assert false; }", VerificationOutcome.Verified)]
  [InlineData("while (true || b) { } assert false;", VerificationOutcome.Verified)]
  [InlineData("if (!true) { return; } assert false;", VerificationOutcome.Failed)]
  [InlineData("while (!true) { } assert false;", VerificationOutcome.Failed)]
  [InlineData("while (true || b) { assert false; }", VerificationOutcome.Failed)]
  public async Task ACheckThatNoPathReachesKeepsItsGoals(string body, VerificationOutcome expected) {
    var program = $"procedure P(b: bool); implementation P(b: bool) {{ {body} }}";
    Assert.NotEmpty(PathsOf(program).Goals);
    await Agree(program, expected);
  }

  /// <summary>
  /// The code left out surrounds a check in each kind of block. Each program checks <c>{C}</c> where <c>x &gt; 0</c>, and
  /// what is left out would make it hold, or fail, if B3 ran it into the check.
  /// </summary>
  [Theory]
  [InlineData("in the then branch", "if (c) { assert {C}; {N} } else { y := -5; {N} } {N}")]
  [InlineData("in the else branch", "if (c) { y := -5; {N} } else { assert {C}; {N} } {N}")]
  [InlineData("after a branch that returns", "if (c) { y := -5; {N} return; } assert {C}; {N}")]
  [InlineData("after a branch that goes past it", "if (c) { y := -5; {N} goto Done; } assert {C}; {N} Done: {N}")]
  [InlineData("in a loop", "while (y < 9) invariant y > 0; { assert {C}; y := 1; } {N}")]
  [InlineData("after a loop that is left", "while (x < 9) invariant y > 0; { if (c) { y := -5; {N} return; } y := y + 1; } assert {C}; {N}")]
  [InlineData("after a loop with a break", "while (true) invariant y > 0; { if (c) { break; } y := y + 1; } assert {C}; {N}")]
  public async Task ACheckAmongDeadCodeKeepsItsMeaning(string row, string template) {
    Assert.NotNull(row);
    string Program(string condition) =>
      "procedure P(x: int, c: bool); implementation P(x: int, c: bool) { var b: bool; var y: int;\n" +
      $"y := x; assume y > 0; {template.Replace("{C}", condition).Replace("{N}", Branches(12))} }}";
    await Agree(Program("y > -1"), VerificationOutcome.Verified);
    await Agree(Program("y > 1"), VerificationOutcome.Failed);
    await Agree(Program("false"), VerificationOutcome.Failed);
  }

  // Issue 806 (https://github.com/erniecohen/dafny/issues/806): the paths of a program join again, so branches in a row
  // no longer multiply its goals. Agree runs every control of this file in joined form too, and B3JoinsTests compares
  // the two forms without a solver.

  /// <summary>
  /// Twenty branches in a row, or two hundred, have one goal. A local and a global variable are assigned in both arms. No
  /// path of the twenty adds less than 20 or more than 40. That each path adds the same to both is a harder question,
  /// natively too: the solver takes the paths apart again. So it is asked about few branches.
  /// </summary>
  [Theory]
  [InlineData(8)]
  [InlineData(20)]
  [InlineData(200)]
  public async Task BranchesInARowHaveOneGoal(int branches) {
    string Program(string condition) =>
      "var h: int; procedure P(x: int); modifies h; implementation P(x: int) { var b: bool; var y: int;\n" +
      "h := x; y := 0;\n" +
      string.Concat(Enumerable.Repeat("havoc b; if (b) { y := y + 1; h := h + 1; } else { y := y + 2; h := h + 2; }\n", branches)) +
      $"assert {condition}; }}";
    // Without this, a program that kept its branches would hang the count of its paths, and B3, instead of failing.
    Assert.DoesNotContain("\n  } ", Lowered(Program("y > 0"), joinThreshold: 0));
    Assert.Equal(1, PathsOf(Program("y > 0"), 0).Goals.Count);
    async Task Check(string condition, VerificationOutcome expected) =>
      Assert.Equal(expected, (await Verify(Program(condition), joinThreshold: 0)).Outcome);
    await Check($"y >= {branches} && y <= {2 * branches}", VerificationOutcome.Verified);
    await Check($"h >= x + {branches} && h <= x + {2 * branches}", VerificationOutcome.Verified);
    await Check("h == old(h) + y", VerificationOutcome.Failed);
    await Check("false", VerificationOutcome.Failed);
    if (branches == 8) { await Check("h == x + y", VerificationOutcome.Verified); }
    if (branches <= 20) {
      await Check($"y > {branches}", VerificationOutcome.Failed);
      await Check($"h < x + {2 * branches}", VerificationOutcome.Failed);
      Assert.Equal(VerificationOutcome.Failed, await Native(Program($"y < {2 * branches}")));
    }
  }

  /// <summary>
  /// After a join the program knows what each path knows, and no more: which values go together, and nothing from an arm
  /// that was not taken.
  /// </summary>
  [Theory]
  [InlineData("if (b) { y := 1; z := 1; } else { y := 2; z := 2; }", "y == z", "y == 1")]
  [InlineData("if (b) { y := 1; } else { y := 2; } if (c) { z := y; } else { z := 0; }", "c ==> z == y", "z == y")]
  [InlineData("y := x; if (b) { y := y + 1; } else { z := y; assume z == 5; }", "b || x == 5", "x == 5")]
  [InlineData("if (b) { assume x > 0; } else { assume x < 0; }", "x != 0", "x > 0")]
  [InlineData("if (b) { assume x > 0; assume x < 0; } else { y := x; }", "y == x && !b", "false")]
  [InlineData("if (*) { y := 1; } else { y := 2; }", "y == 1 || y == 2", "y == 2")]
  [InlineData("if (b) { havoc y; assume y > x; } else { y := x; }", "y >= x", "y > x")]
  [InlineData("z := x; if (b) { if (c) { y := 1; } else { y := 2; z := y; } } else { y := 3; } if (c) { assert z == x; }", "y != 3 || !b", "z == x")]
  [InlineData("call C(); if (b) { call C(); }", "g > 0", "g > 1")]
  // Jumps, returns and the ends of loops.
  [InlineData("y := 0; while (*) { while (*) { if (*) { y := 1; break; } if (*) { y := 2; goto Out; } } y := 3; } y := 4; Out: assume true;",
    "y == 2 || y == 4", "y == 4")]
  [InlineData("y := 0; if (b) { y := 1; if (c) { return; } } y := y + 1;", "y == 1 || !c", "y == 1")]
  [InlineData("y := 1; if (b) { y := 2; goto Out; } if (c) { y := 3; goto Out; } y := 4; Out: assume true;", "y == 3 ==> c", "y != 3")]
  [InlineData("y := 1; if (b) { y := 2; goto Out; } return; Out: assume true;", "y == 2 && b", "y == 1")]
  [InlineData("while (*) invariant g == old(g); { if (b) { g := g + 1; if (c) { break; } g := g - 1; } }", "g == old(g) || (b && c)", "g == old(g)")]
  public async Task AJoinKnowsWhatEachPathKnows(string body, string holds, string fails) {
    string Program(string condition) =>
      "var g: int; procedure C(); modifies g; ensures g > 0;\n" +
      "procedure P(x: int, b: bool, c: bool); modifies g; implementation P(x: int, b: bool, c: bool) {\n" +
      $"var y: int; var z: int; {body} assert {condition}; }}";
    await Agree(Program(holds), VerificationOutcome.Verified);
    await Agree(Program(fails), VerificationOutcome.Failed);
    await Agree(Program("false"), VerificationOutcome.Failed);
  }

  /// <summary>Where no path gets to the assertion, it holds, joined or not.</summary>
  [Theory]
  [InlineData("if (b) { return; } else { return; }")]
  [InlineData("while (true) { if (b) { return; } }")]
  [InlineData("if (b) { goto Out; } return; Out: assume !b;")]
  public async Task AnUnreachableAssertionStaysProved(string body) =>
    await Agree($"procedure P(b: bool); implementation P(b: bool) {{ {body} assert false; }}", VerificationOutcome.Verified);

  /// <summary>By default, and up to the threshold, the program is the one without joins, to the last character.</summary>
  [Fact]
  public void UpToTheThresholdNothingChanges() {
    var program = $"procedure P(); implementation P() {{ var b: bool; var y: int; {Branches(3)} assert y > 0; }}";
    var expanded = Lowered(program);
    Assert.Contains("} else {", expanded);
    foreach (var threshold in new[] { 8, 9, int.MaxValue }) { Assert.Equal(expanded, Lowered(program, joinThreshold: threshold)); }
    foreach (var threshold in new[] { 0, 7 }) { Assert.DoesNotContain("} else {", Lowered(program, joinThreshold: threshold)); }
  }

  /// <summary>
  /// Makes each quantifier over the one variable <c>none</c> a quantifier over no variables, as Dafny builds it for an
  /// extreme predicate without parameters. The parser requires a bound variable, or a type variable.
  /// </summary>
  private sealed class EmptyBinders : Bpl.StandardVisitor {
    public override Bpl.QuantifierExpr VisitQuantifierExpr(Bpl.QuantifierExpr node) {
      if (node.Dummies is [{ Name: "none" }]) { node.Dummies.Clear(); }
      return base.VisitQuantifierExpr(node);
    }
  }

  /// <summary>
  /// Makes each call argument that is the bare identifier <c>wildcard</c> a wildcard argument (a null argument of the
  /// call, printed <c>*</c>), before resolution. The pinned Boogie's parser accepts no wildcard in a call's arguments
  /// (CallParams in BoogiePL.atg), but its resolver, type checker and call desugaring all handle one.
  /// </summary>
  private static void Wildcard(Bpl.Program program) {
    foreach (var call in program.Implementations.SelectMany(i => i.StructuredStmts.BigBlocks)
               .SelectMany(b => b.simpleCmds).OfType<Bpl.CallCmd>()) {
      for (var i = 0; i < call.Ins.Count; i++) {
        if (call.Ins[i] is Bpl.IdentifierExpr { Name: "wildcard" }) { call.Ins[i] = null; }
      }
    }
  }

  private static string Dotnet => Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") is { Length: > 0 } host
    ? host : Process.GetCurrentProcess().MainModule!.FileName;

  private static string Z3 => Path.Combine(AppContext.BaseDirectory, "z3", "bin",
    "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : ""));
}
