using DafnyCore.Test.Resolver;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Verification;

[Collection("Cardinality resolution")]
public class BitvectorLambdaPreparationTests {
  [Theory]
  [InlineData(false, false)]
  [InlineData(false, true)]
  [InlineData(true, false)]
  [InlineData(true, true)]
  public async Task BuiltinsReplaceOnlyLambdaOperationsAndNeedNoAxioms(bool refresh, bool freeVariables) {
    var program = await ModuleTranslationCacheTests.Resolve("""
      module Boundary {
        class Cell { var x: bv8 }
        function Narrow(c: Cell): () ~> bv1 {
          () requires c.x <= 1 reads c => c.x as bv1
        }
        function Widen(c: Cell): () ~> bv16 { () reads c => c.x as bv16 }
        function Outside(v: bv8): bv1 requires v <= 1 { v as bv1 }
        function OutsideWide(v: bv8): bv16 { v as bv16 }
      }
      """, refresh: refresh, cached: false);
    program.Options.FreeVarLambdaLifting = freeVariables;
    var module = program.RawModules().Single(m => m.Name == "Boundary");
    var graph = new BoogieGenerator(program.Reporter, new ProofDependencyManager(),
      new(program.Options)).DoTranslation(program, module);
    var functions = graph.Functions.Where(f =>
      f.Name.StartsWith("$BvExtract$") || f.Name.StartsWith("$BvConcat$")).ToList();
    if (freeVariables) {
      Assert.Empty(functions);
    } else {
      Assert.Equal(2, functions.Count);
      Assert.Contains(functions, f => f.Name == "$BvExtract$8$1$0" &&
        Bpl.QKeyValue.FindStringAttribute(f.Attributes, "bvbuiltin") == "(_ extract 0 0)");
      Assert.Contains(functions, f => f.Name == "$BvConcat$8$8" &&
        Bpl.QKeyValue.FindStringAttribute(f.Attributes, "bvbuiltin") == "concat");
      Assert.All(functions, f => {
        Assert.Null(f.Body);
        Assert.Null(f.DefinitionAxiom);
      });
      var text = ModuleTranslationCache.Emit(graph, program.Options);
      // Ordinary conversions outside lambdas retain their dedicated Boogie nodes.
      Assert.Contains("[1:0]", text);
      Assert.Contains(" ++ ", text);
    }
    Assert.Equal(0, graph.Resolve(program.Options));
    Assert.Equal(0, graph.Typecheck(program.Options));
    Bpl.LambdaHelper.ExpandLambdas(program.Options, graph);
  }
}
