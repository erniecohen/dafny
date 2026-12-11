// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System.Reactive.Linq;
using DafnyCore.Test.Resolver;
using Microsoft.Boogie;
using Microsoft.Dafny;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class FunctionCollectionResultAxiomTests {
  [Theory]
  [InlineData("Seq", true)]
  [InlineData("Seq", false)]
  [InlineData("MultiSet", true)]
  [InlineData("MultiSet", false)]
  public async Task NativeEqualityNeedsBothBoxingRoundTrips(string representation, bool represented) {
    var program = await ModuleTranslationCacheTests.Resolve("function F(): () -> int { () => 0 }", cached: false);
    var options = program.Options;
    options.Set(CommonOptionBag.AdditionalAxioms, true);
    options.Set(CommonOptionBag.FunctionCollectionResults, true);
    options.VcsCores = 2;
    options.TimeLimit = 20;
    var solver = "z3-5.1.0" + (OperatingSystem.IsWindows() ? ".exe" : "");
    options.ProverOptions.Add("PROVER_PATH=" + Path.Combine(AppContext.BaseDirectory, "z3", "bin", solver));
    var translated = new BoogieGenerator(program.Reporter, new ProofDependencyManager(), new(options))
      .DoTranslation(program, program.DefaultModuleDef);
    var declarations = new Bpl.Program();
    foreach (var declaration in translated.TopLevelDeclarations.Where(d => d is not Implementation)) {
      declarations.AddTopLevelDeclaration(declaration);
    }
    using var text = new StringWriter();
    using (var writer = new TokenTextWriter(text, options)) { declarations.Emit(writer); }
    // Wrong-representation unboxing may identify distinct boxes. It must not
    // establish boxed equality. The final false assertion is a live countermodel
    // control, independent of the source language's typed result restrictions.
    var premises = represented
      ? $"assume x == $Box($Unbox(x): {representation}); assume y == $Box($Unbox(y): {representation});"
      : "assume x != y;";
    var conclusion = represented
      ? "assert $FunctionResultEq0(x, y);"
      : "assert !$FunctionResultEq0(x, y); assert false;";
    var source = text.ToString() + $$"""
      procedure CollectionGuardControl(x: Box, y: Box);
      implementation CollectionGuardControl(x: Box, y: Box) {
        {{premises}}
        assume $Unbox(x): {{representation}} == $Unbox(y): {{representation}};
        {{conclusion}}
      }
      """;
    Assert.Equal(0, Bpl.Parser.Parse(source, "collection-result-guard.bpl", out var graph));
    using var engine = new ExecutionEngine(options, new EmptyVerificationResultCache(), TaskScheduler.Default);
    var task = Assert.Single(await engine.GetVerificationTasks(graph, default));
    var result = Assert.IsType<Completed>(await task.TryRun()!.LastAsync());
    Assert.Equal(represented ? SolverOutcome.Valid : SolverOutcome.Invalid, result.Result.Outcome);
    if (!represented) {
      var counterexample = Assert.Single(result.Result.CounterExamples);
      var failing = Assert.IsType<Bpl.LiteralExpr>(counterexample.FailingAssert.Expr);
      Assert.True(failing.isBool);
      Assert.False(failing.asBool);
    }
  }
}
