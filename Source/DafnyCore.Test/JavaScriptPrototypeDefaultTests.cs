// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using Microsoft.Dafny;
using Microsoft.Dafny.Compilers;
using DafnyType = Microsoft.Dafny.Type;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class JavaScriptPrototypeDefaultTests {
  [Fact]
  public async Task RejectsCodatatypeStorage() {
    var (generator, fieldType) = await FieldDefault("""
      module {:extern "Native"} Owner {
        codatatype Stream = Cons(h: int, t: Stream)
        class {:extern} Cell {
          var Value: Stream
          constructor {:extern} ()
          function Read(): int reads this { 0 }
        }
      }
      """);
    // The recursive-group resolver normally rejects this declaration first.
    // Check the backend boundary directly: inspecting its default must terminate.
    Assert.Equal("codatatype defaults are not supported", generator.PrototypeDefaultProblem(fieldType));
  }

  [Theory]
  [InlineData("int", null)]
  [InlineData("array?<int>", null)]
  [InlineData("seq<array<int>>", null)]
  [InlineData("array<int>", "the default may contain mutable reference storage")]
  public async Task NestedGroundingDefaultsPreserveReferenceRestrictions(string element, string? diagnostic) {
    var (generator, fieldType) = await FieldDefault($$"""
      module {:extern "Native"} Owner {
        datatype Box<T(0)> = Box(value: T)
        class {:extern} Cell {
          var Value: Box<Box<{{element}}>>
          constructor {:extern} ()
          function Read(): int reads this { 0 }
        }
      }
      """);
    Assert.Equal(diagnostic, generator.PrototypeDefaultProblem(fieldType));
  }

  [Theory]
  [InlineData("array<int>", true, null)]
  [InlineData("array2<int>", true, null)]
  [InlineData("array3<T>", true, null)]
  [InlineData("Alias<T>", true, null)]
  [InlineData("() -> array<int>", true, null)]
  [InlineData("int -> Box<array<int>>", true, null)]
  [InlineData("int -> seq<array<int>>", false, null)]
  [InlineData("() -> int", false, null)]
  [InlineData("array?<T>", false, null)]
  [InlineData("int", false, null)]
  [InlineData("T", false, "the default requires a per-instance type descriptor")]
  [InlineData("Box<array<int>>", false, "the default may contain mutable reference storage")]
  [InlineData("Shared", false, "the witness may return mutable reference storage")]
  [InlineData("Selected", false, "the default may contain mutable reference storage")]
  public async Task OnlyFreshArraysUseReceiverLocalDefaults(string type, bool perReceiver, string? diagnostic) {
    var (generator, fieldType) = await FieldDefault($$"""
      module {:extern "Native"} Owner {
        type Alias<T> = array<T>
        datatype Box<T(0)> = Box(value: T)
        function {:extern} Witness(): array?<int>
        type Shared = a: array?<int> | true witness Witness()
        function {:extern} NonNullWitness(): array<int>
        type Selected = a: array<int> | true witness NonNullWitness()
        class {:extern} Cell<T(0)> {
          var Value: {{type}}
          constructor {:extern} ()
          function Read(): int reads this { 0 }
        }
      }
      """);
    Assert.Equal(perReceiver, generator.UsesPerReceiverPrototypeDefault(fieldType));
    Assert.Equal(diagnostic, generator.PrototypeDefaultProblem(fieldType));
  }

  private static async Task<(JavaScriptCodeGenerator Generator, DafnyType FieldType)> FieldDefault(string source) {
    DafnyType.ResetScopes();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.TypeSystemRefresh, true);
    options.Set(CommonOptionBag.OptimizeErasableDatatypeWrapper, false);
    var reporter = new BatchErrorReporter(options);
    var parsed = await ProgramParser.Parse(source, new Uri("untitled:js-prototype-default.dfy"), reporter);
    await new ProgramResolver(parsed.Program).Resolve(CancellationToken.None);
    Assert.False(reporter.HasErrors, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(message => message.Message)));
    var owner = parsed.Program.DefaultModuleDef.TopLevelDecls.OfType<LiteralModuleDecl>()
      .Single(module => module.Name == "Owner").ModuleDef;
    var cell = owner.TopLevelDecls.OfType<ClassDecl>().Single(type => type.Name == "Cell");
    var field = cell.Members.OfType<Field>().Single(member => member.Name == "Value");
    return (new JavaScriptCodeGenerator(options, reporter), field.Type);
  }
}
