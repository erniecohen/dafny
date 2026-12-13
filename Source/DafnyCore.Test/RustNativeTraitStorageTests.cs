using System.IO;
using Microsoft.Dafny;
using Microsoft.Dafny.Compilers;
using Type = Microsoft.Dafny.Type;

namespace DafnyCore.Test;

public class RustNativeTraitStorageTests {
  private sealed class FailingTypeGenerator : DafnyCodeGenerator {
    public FailingTypeGenerator(DafnyOptions options)
      : base(options, new BatchErrorReporter(options), "_", false, false) { }

    protected override bool UsesNativeTraitStorage => true;

    public TopLevelDeclWithMembers Context {
      get => thisContext;
      set => thisContext = value;
    }

    protected override DAST.Type GenType(Type type) {
      if (thisContext == null) {
        throw new InvalidOperationException("injected inherited-type translation failure");
      }
      return base.GenType(type);
    }

    public void EmitNativeAccessor(Field field, bool setter) {
      if (setter) {
        EmitInheritedFieldSetter(field, Type.Int, null!);
      } else {
        EmitInheritedFieldGetter(field, Type.Int, null!);
      }
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public void RestoresOwnerAfterNativeHookTypeTranslationFails(bool setter) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    var module = new ModuleDefinition(Token.NoToken, new Name("OwnerModule"), [],
      ModuleKindEnum.Concrete, false, null, null, null);
    var owner = new ClassDecl(Token.NoToken, new Name("Owner"), null, [], module, [], [], false);
    var field = new Field(Token.NoToken, new Name("value"), false, Type.Int, null);
    var generator = new FailingTypeGenerator(options) { Context = owner };

    var error = Assert.Throws<InvalidOperationException>(() => generator.EmitNativeAccessor(field, setter));

    Assert.Equal("injected inherited-type translation failure", error.Message);
    Assert.Same(owner, generator.Context);
  }
}
