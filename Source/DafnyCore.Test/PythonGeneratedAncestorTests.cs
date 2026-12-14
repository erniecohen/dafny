using Microsoft.Dafny;
using Microsoft.Dafny.Compilers;

namespace DafnyCore.Test;

public class PythonGeneratedAncestorTests {
  private readonly ModuleDefinition module = new DefaultModuleDefinition();

  private TraitDecl Trait(string name, params TraitDecl[] parents) {
    return new TraitDecl(Token.NoToken, new Name(name), module, [], [], null, false, []) {
      ParentTraitHeads = parents.ToList()
    };
  }

  private ClassDecl Class(params TraitDecl[] parents) {
    return new ClassDecl(Token.NoToken, new Name("Child"), null, [], module, [], [], false) {
      ParentTraitHeads = parents.ToList()
    };
  }

  [Fact]
  public void GeneratedDiamondIsEligibleRegardlessOfDeclarationOrder() {
    var root = Trait("Root");
    var left = Trait("Left", root);
    var right = Trait("Right", root);
    var child = Class(left, right);
    TopLevelDecl[] declarations = [child, right, root, left];

    var early = PythonCodeGenerator.EarlyGroupDeclarations(declarations);

    Assert.True(early.SetEquals(declarations));
  }

  [Fact]
  public void ImplicitObjectDoesNotNeedAGroupDeclaration() {
    var child = Class(Trait("object"));

    Assert.Contains(child, PythonCodeGenerator.EarlyGroupDeclarations([child]));
  }

  [Fact]
  public void AbsentAncestorExcludesEveryDescendant() {
    // Foreign and out-of-group declarations have no group emission writer.
    var outside = Trait("Outside");
    var middle = Trait("Middle", outside);
    var child = Class(middle);
    var independent = Class();

    var early = PythonCodeGenerator.EarlyGroupDeclarations([child, middle, independent]);

    Assert.Equal(independent, Assert.Single(early));
  }

  [Fact]
  public void CyclicAncestorGraphDoesNotBecomeEligible() {
    // A resolved source rejects this already; do not turn a malformed graph into
    // an early-emission permission if the classifier is called independently.
    var first = Trait("First");
    var second = Trait("Second", first);
    first.ParentTraitHeads.Add(second);
    var child = Class(first);

    Assert.Empty(PythonCodeGenerator.EarlyGroupDeclarations([first, child, second]));
  }

  [Fact]
  public void DatatypeClassCreationIsOutsideTheAdmission() {
    var constructor = new DatatypeCtor(Token.NoToken, new Name("Only"), false, [], null);
    var datatype = new IndDatatypeDecl(Token.NoToken, new Name("D"), module, [], [constructor], [], [], null, false);

    Assert.Empty(PythonCodeGenerator.EarlyGroupDeclarations([datatype]));
  }
}
