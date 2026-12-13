// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using DafnyCore.Test.Resolver.Cardinality;
using Microsoft.Dafny;
using DafnyType = Microsoft.Dafny.Type;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class FunctionDomainQuantifierTests {
  [Theory]
  [InlineData(false, false, "forall")]
  [InlineData(false, true, "forall")]
  [InlineData(true, false, "forall")]
  [InlineData(true, true, "forall")]
  [InlineData(false, false, "set")]
  [InlineData(false, true, "set")]
  [InlineData(true, false, "set")]
  [InlineData(true, true, "set")]
  [InlineData(false, false, "map")]
  [InlineData(false, true, "map")]
  [InlineData(true, false, "map")]
  [InlineData(true, true, "map")]
  public async Task InstantiationCannotGainAnUncheckedAllocationPremise(bool refresh, bool noReferences, string kind) {
    var characteristic = noReferences ? "(!new)" : "";
    var precondition = kind switch {
      "forall" => "forall t: T | t in values :: true",
      "set" => "|set t: T | t in values :: t| == 0",
      "map" => "|map t: T | t in values :: 0| == 0",
      _ => throw new ArgumentOutOfRangeException(nameof(kind))
    };
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync($$"""
      ghost function F<T{{characteristic}}>(values: seq<T>): seq<object?> --> int {
        (xs: seq<object?>) requires ({{precondition}}) => |xs|
      }
      """, refresh);
    Assert.Equal(0, reporter.ErrorCount);
    var function = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>().Single();
    var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
    var original = FindBinder(lambda.Range!);
    Assert.NotNull(original);
    Assert.Equal(noReferences, BoogieGenerator.HasHeapIndependentComprehensionDomain(original));

    // The real substituter changes the binder to int but retains the source
    // collection-bound type. A later instantiation cannot justify a stronger
    // lambda check that was never performed on the unrestricted declaration.
    var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
      new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
    var instantiated = Assert.IsAssignableFrom<ComprehensionExpr>(substituter.Substitute(original));
    Assert.Same(DafnyType.Int, instantiated.BoundVars.Single().Type);
    Assert.Equal(noReferences, BoogieGenerator.HasHeapIndependentComprehensionDomain(instantiated));
  }

  private static ComprehensionExpr? FindBinder(Expression expression) {
    expression = expression.Resolved;
    return expression as ComprehensionExpr ??
      expression.SubExpressions.Select(FindBinder).FirstOrDefault(binder => binder != null);
  }
}
