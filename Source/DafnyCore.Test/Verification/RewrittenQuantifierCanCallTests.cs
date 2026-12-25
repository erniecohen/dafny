// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System.Reactive.Linq;
using Microsoft.Boogie;
using Microsoft.Dafny;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Verification;

/// <summary>
/// Trigger selection may name a subexpression of a quantifier, "forall j :: G(j) ==> F(j) &lt;= F(j + F(j))" becoming
/// "forall j, t | t == j + F(j) :: ...", and it may merge the parts of a split quantifier in another order.  The
/// can-call facts of the result must still be the ones that the well-formedness check justifies
/// (https://github.com/erniecohen/dafny/issues/847).
///
/// Whether a wrong fact lets a program prove false depends on the terms the solver happens to have, so most tests
/// here look at the facts themselves: in every assumption of the generated program, F#canCall on a quantified
/// variable must have the guard G among its antecedents.
/// </summary>
[Collection("Obligation translation")]
public class RewrittenQuantifierCanCallTests {
  private const string Declarations =
    "predicate G(i: int) { 0 < i } " +
    "predicate Q(i: int) { true } " +
    "function H(i: int): int { i } " +
    "function F(i: int): int requires G(i) ensures 0 < F(i) { i } ";

  private static async Task<(DafnyOptions, Bpl.Program)> Translate(string source, bool legacy, bool quantifiedCheckCallFacts = false) {
    Microsoft.Dafny.Type.ResetScopes();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.LegacyRewrittenQuantifierCanCalls, legacy);
    options.Set(CommonOptionBag.QuantifiedCheckCallFacts, quantifiedCheckCallFacts);
    var reporter = new BatchErrorReporter(options);
    var result = await ProgramParser.Parse(source, new Uri("untitled:rewritten.dfy"), reporter);
    await new ProgramResolver(result.Program).Resolve(CancellationToken.None);
    Assert.True(reporter.ErrorCount == 0, string.Join("\n", reporter.AllMessages.Select(message => message.Message)));
    var program = Assert.Single(BoogieGenerator.Translate(result.Program, reporter), pair => pair.Item2.Implementations.Any());
    return (options, program.Item2);
  }

  /// <summary>
  /// The antecedents under which "e", when assumed, gives each F#canCall fact about a variable bound in "e".
  /// </summary>
  private static IEnumerable<(Bpl.Expr Argument, List<Bpl.Expr> Antecedents)> Facts(Bpl.Expr e, List<Bpl.Expr> antecedents, bool quantified) {
    switch (e) {
      case Bpl.QuantifierExpr quantifier:
        return Facts(quantifier.Body, antecedents, true);
      case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.And } } and:
        return and.Args.SelectMany(arg => Facts(arg, antecedents, quantified));
      case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Imp } } imp:
        return Facts(imp.Args[1], antecedents.Concat(Conjuncts(imp.Args[0])).ToList(), quantified);
      case NAryExpr application when quantified && IsCall(application, "F#canCall"):
        return [(application.Args[^1], antecedents)];
      default:
        return [];
    }
  }

  /// <summary>
  /// The same for "e" when it is checked: what is assumed are the antecedents in it, for example an induction hypothesis.
  /// </summary>
  private static IEnumerable<(Bpl.Expr Argument, List<Bpl.Expr> Antecedents)> FactsInCheck(Bpl.Expr e, List<Bpl.Expr> antecedents, bool quantified) {
    switch (e) {
      case Bpl.QuantifierExpr quantifier:
        return FactsInCheck(quantifier.Body, antecedents, true);
      case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.And } } and:
        return and.Args.SelectMany(arg => FactsInCheck(arg, antecedents, quantified));
      case NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Imp } } imp:
        return Facts(imp.Args[0], antecedents, quantified)
          .Concat(FactsInCheck(imp.Args[1], antecedents.Concat(Conjuncts(imp.Args[0])).ToList(), quantified));
      default:
        return [];
    }
  }

  private static IEnumerable<Bpl.Expr> Conjuncts(Bpl.Expr e) {
    return e is NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.And } } and ? and.Args.SelectMany(Conjuncts) : [e];
  }

  private static bool IsCall(Bpl.Expr e, params string[] names) {
    return e is NAryExpr { Fun: Bpl.FunctionCall call } && names.Any(name => call.FunctionName == "_module.__default." + name);
  }

  /// <summary>
  /// Whether "e" has a call of G: on "argument" itself if that is a variable of the program, and otherwise on anything.
  /// </summary>
  private static bool IsGuardFor(Bpl.Expr e, Bpl.Expr argument) {
    var calls = new List<NAryExpr>();
    new CallCollector(calls).VisitExpr(e);
    return calls.Any(call => IsCall(call, "G") &&
      (argument is not Bpl.IdentifierExpr { Name: var name } || name.StartsWith("_t#") || call.Args[^1].ToString() == name));
  }

  private sealed class CallCollector(List<NAryExpr> calls) : ReadOnlyVisitor {
    public override Bpl.Expr VisitNAryExpr(NAryExpr node) {
      calls.Add(node);
      return base.VisitNAryExpr(node);
    }

    // A guard on the variable of another quantifier is no guard.
    public override Bpl.QuantifierExpr VisitQuantifierExpr(Bpl.QuantifierExpr node) {
      return node;
    }
  }

  /// <summary>
  /// How many facts F#canCall there are in what the program assumes, and the ones among them without a guard.
  /// </summary>
  private static (int All, List<string> Unguarded) Collect(Bpl.Program program) {
    var assumed = program.Axioms.Select(axiom => axiom.Expr)
      .Concat(program.Procedures.SelectMany(p => p.Requires.Select(r => r.Condition).Concat(p.Ensures.Select(r => r.Condition))))
      .Concat(program.Implementations.SelectMany(i => i.Blocks).SelectMany(b => b.Cmds).OfType<AssumeCmd>().Select(c => c.Expr));
    // The axioms of F itself say what follows from "F#canCall(i)" and from "F#requires(i)".
    var check = program.Implementations.SelectMany(i => i.Blocks).SelectMany(b => b.Cmds).OfType<AssertCmd>().Select(c => c.Expr)
      .Concat(program.Procedures.SelectMany(p => p.Requires.Where(r => !r.Free).Select(r => r.Condition)
        .Concat(p.Ensures.Where(r => !r.Free).Select(r => r.Condition))));
    var facts = assumed.SelectMany(e => Facts(e, [], false)).Concat(check.SelectMany(e => FactsInCheck(e, [], false)))
      .Where(fact => !fact.Antecedents.Any(e => IsCall(e, "F#canCall", "F#requires"))).ToList();
    return (facts.Count, facts.Where(fact => !fact.Antecedents.Any(e => IsGuardFor(e, fact.Argument)))
      .Select(fact => string.Join(" ==> ", fact.Antecedents) + $" ==> F#canCall({fact.Argument})").ToList());
  }

  [Theory]
  // the quantifier in a precondition, a postcondition, a function body, an assertion, an assumption, an invariant
  [InlineData("lemma L() requires forall i :: G(i) ==> F(i) <= F(i + F(i)) {}")]
  [InlineData("lemma L() ensures forall i :: G(i) ==> F(i) <= F(i + F(i)) {}")]
  [InlineData("ghost predicate L() { forall i :: G(i) ==> F(i) <= F(i + F(i)) }")]
  [InlineData("lemma L() { assert forall i :: G(i) ==> F(i) <= F(i + F(i)); }")]
  [InlineData("lemma L() { assume {:axiom} forall i :: G(i) ==> F(i) <= F(i + F(i)); }")]
  [InlineData("lemma L() { while * invariant forall i :: G(i) ==> F(i) <= F(i + F(i)) {} }")]
  // an induction hypothesis
  [InlineData("lemma L() { assert forall i: nat {:induction i} :: G(i) ==> F(i) <= F(i + F(i)); }")]
  // the guard in the range
  [InlineData("lemma L() requires forall i | G(i) :: F(i) <= F(i + F(i)) {}")]
  // an exists
  [InlineData("lemma L() requires exists i :: G(i) && F(i) <= F(i + F(i)) {}")]
  [InlineData("ghost predicate L() { exists i :: G(i) && F(i) <= F(i + F(i)) }")]
  [InlineData("lemma L() { assert exists i :: G(i) && F(i) <= F(i + F(i)); }")]
  // several named terms
  [InlineData("lemma L() requires forall i :: G(i) ==> F(i) <= F(i + F(i)) + F(F(i)) {}")]
  // an inner quantifier, with the guard outside it
  [InlineData("lemma L() requires forall i :: G(i) ==> forall j :: Q(j) ==> G(j) ==> F(i) + F(j) <= F(j + F(j)) {}")]
  // a split quantifier
  [InlineData("lemma L() requires forall i :: G(i) ==> Q(i) && F(i) <= F(i + F(i)) {}")]
  // an exists that is given a name for its witness
  [InlineData("lemma L() { if i :| G(i) && F(i) <= F(i + F(i)) {} }")]
  [InlineData("lemma L() { if i: int :| G(i) && (exists j :: G(j) && F(j) <= F(j + F(j)) + i) {} }")]
  // a substitution
  [InlineData("ghost predicate P(k: int) { forall i :: G(i) ==> F(i) <= F(i + F(i)) + k } lemma L(n: int) requires P(n + 1) { assert P(n + 1); }")]
  [InlineData("lemma M(k: int) ensures forall i :: G(i) ==> F(i) <= F(i + F(i)) + k lemma L(n: int) { M(n + 1); }")]
  // a forall statement
  [InlineData("lemma L() { forall i | G(i) ensures F(i) <= F(i + F(i)) {} }")]
  [InlineData("lemma M(i: int) requires G(i) ensures F(i) <= F(i + F(i)) lemma L() { forall i | G(i) { M(i); } }")]
  public async Task NamedTermsKeepTheirGuards(string lemma) {
    var (_, program) = await Translate(Declarations + lemma, false);
    var (all, unguarded) = Collect(program);
    Assert.NotEqual(0, all);
    Assert.Empty(unguarded);
    // Not vacuous: the old rule is caught.
    (_, program) = await Translate(Declarations + lemma, true);
    Assert.NotEmpty(Collect(program).Unguarded);
  }

  /// <summary>
  /// With --quantified-check-call-facts, a checked quantifier has the facts as an antecedent.
  /// </summary>
  [Theory]
  [InlineData("lemma L() { assert forall i :: G(i) ==> F(i) <= F(i + F(i)); }")]
  [InlineData("lemma L() ensures forall i :: G(i) ==> F(i) <= F(i + F(i)) {}")]
  public async Task FactsInCheckedQuantifiersKeepTheirGuards(string lemma) {
    var (_, program) = await Translate(Declarations + lemma, false, true);
    var (all, unguarded) = Collect(program);
    Assert.True(all > Collect((await Translate(Declarations + lemma, false)).Item2).All);
    Assert.Empty(unguarded);
    (_, program) = await Translate(Declarations + lemma, true, true);
    Assert.NotEmpty(Collect(program).Unguarded);
  }

  [Fact]
  public async Task CloneKeepsTheSource() {
    Microsoft.Dafny.Type.ResetScopes();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    var reporter = new BatchErrorReporter(options);
    var result = await ProgramParser.Parse(Declarations + "lemma L() requires forall i :: G(i) ==> F(i) <= F(i + F(i)) {}",
      new Uri("untitled:clone.dfy"), reporter);
    await new ProgramResolver(result.Program).Resolve(CancellationToken.None);
    Assert.Equal(0, reporter.ErrorCount);
    var lemma = result.Program.DefaultModuleDef.TopLevelDecls.OfType<TopLevelDeclWithMembers>()
      .SelectMany(d => d.Members).OfType<Lemma>().Single(member => member.Name == "L");
    var written = Assert.IsType<Microsoft.Dafny.ForallExpr>(lemma.Req[0].E);
    var rewritten = Assert.IsType<Microsoft.Dafny.ForallExpr>(Assert.Single(written.SplitQuantifier));
    Assert.NotNull(rewritten.Source);
    var clone = Assert.IsType<Microsoft.Dafny.ForallExpr>(new Cloner(false, true).CloneExpr(rewritten));
    Assert.NotNull(clone.Source?.Definitions);
    Assert.NotSame(rewritten.Source.Term, clone.Source.Term);
  }

  [Theory]
  // The parts get the same triggers, except that H(i) would loop in the second one, and is not named.  So the first and the third part
  // are merged, ahead of the second one, which guards the third.
  [InlineData("lemma L() requires forall i {:matchinglooprewrite false} :: Q(i) && (if H(i) <= H(i + 1) then G(i) else false) && 0 < F(2 * i) {}")]
  [InlineData("lemma L() requires exists i {:matchinglooprewrite false} :: Q(i) || (if H(i) <= H(i + 1) then !G(i) else true) || 0 < F(2 * i) {}")]
  [InlineData("ghost predicate L() { forall i {:matchinglooprewrite false} :: Q(i) && (if H(i) <= H(i + 1) then G(i) else false) && 0 < F(2 * i) }")]
  public async Task MergedPartsKeepTheirGuards(string lemma) {
    var (_, program) = await Translate(Declarations + lemma, false);
    var (all, unguarded) = Collect(program);
    Assert.NotEqual(0, all);
    Assert.Empty(unguarded);
    (_, program) = await Translate(Declarations + lemma, true);
    Assert.NotEmpty(Collect(program).Unguarded);
  }

  /// <summary>
  /// The precondition of Bad says nothing for i == 0, so it can be met, and Bad must not verify.  "Hint" adds nothing
  /// but the term F(0), as any harmless change of the program might.
  /// </summary>
  [Theory]
  [InlineData(true)]
  [InlineData(false)]
  public async Task AHarmlessTermDoesNotProveFalse(bool legacy) {
    const string source =
      "function F(i: nat): nat requires i > 0 ensures 0 < F(i) <= i { if i % 2 == 1 then 1 else 2 * F(i / 2) } " +
      "lemma Bad(n: nat, i: nat) requires forall j :: 0 < j < i && i <= j + F(j) <= n ==> F(j) <= F(j + F(j)) ensures false { }";
    var (options, program) = await Translate(source, legacy);
    options.VcsCores = 1;
    options.ResourceLimit = 2000000;
    options.ProverOptions.Add("PROVER_PATH=" + Path.Combine(AppContext.BaseDirectory, "z3", "bin",
      "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : "")));
    var bad = Assert.Single(program.Implementations, i => i.Name == "Impl$$_module.__default.Bad");
    foreach (var other in program.Implementations.Where(i => i != bad).ToList()) {
      program.RemoveTopLevelDeclaration(other);
    }
    using var text = new StringWriter();
    using (var writer = new TokenTextWriter(text, options)) { program.Emit(writer); }
    var hinted = text + "function Hint(int): bool; " +
      "procedure Hinted(); free ensures Hint(_module.__default.F($LS($LZ), 0)); ";
    var start = hinted.IndexOf("implementation", StringComparison.Ordinal);
    var body = hinted.IndexOf("$_reverifyPost := false;", start, StringComparison.Ordinal);
    hinted = hinted.Insert(body, "call Hinted(); ");
    Assert.Equal(0, Bpl.Parser.Parse(hinted, "hinted.bpl", out var graph));
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var task = Assert.Single(await engine.GetVerificationTasks(graph, default));
    var result = Assert.IsType<Completed>(await task.TryRun()!.LastAsync());
    Assert.Equal(legacy ? SolverOutcome.Valid : SolverOutcome.Invalid, result.Result.Outcome);
  }
}
