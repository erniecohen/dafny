// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using DafnyCore.Test.Resolver.Cardinality;
using Microsoft.Dafny;
using DafnyType = Microsoft.Dafny.Type;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class FunctionDomainQuantifierTests {
  [Theory]
  [InlineData(false, false)]
  [InlineData(false, true)]
  [InlineData(true, false)]
  [InlineData(true, true)]
  public async Task InstantiationCannotGainAnUncheckedAllocationPremise(bool refresh, bool noReferences) {
    var characteristic = noReferences ? "(!new)" : "";
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync($$"""
      ghost function F<T{{characteristic}}>(values: seq<T>): seq<object?> --> int {
        (xs: seq<object?>) requires (forall t: T | t in values :: true) => |xs|
      }
      """, refresh);
    Assert.Equal(0, reporter.ErrorCount);
    var function = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>().Single();
    var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
    var original = Assert.IsType<ForallExpr>(lambda.Range!.Resolved);
    Assert.Equal(noReferences, BoogieGenerator.HasHeapIndependentQuantifierDomain(original));

    // The real substituter changes the binder to int but retains the source
    // collection-bound type. A later instantiation cannot justify a stronger
    // lambda check that was never performed on the unrestricted declaration.
    var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
      new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
    var instantiated = Assert.IsType<ForallExpr>(substituter.Substitute(original));
    Assert.Same(DafnyType.Int, instantiated.BoundVars.Single().Type);
    Assert.Equal(noReferences, BoogieGenerator.HasHeapIndependentQuantifierDomain(instantiated));
  }
}
