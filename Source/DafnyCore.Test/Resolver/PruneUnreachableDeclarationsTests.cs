using System.Text.RegularExpressions;
using Microsoft.Dafny;
using Microsoft.Dafny.Caching;
using Xunit;

namespace DafnyCore.Test.Resolver;

/// <summary>
/// --prune-unreachable-declarations (https://github.com/erniecohen/dafny/issues/709): a module's translation
/// declares, from the modules it imports, only what its declarations reach, and nothing the full translation
/// does not declare.
/// </summary>
[Collection("Cardinality resolution")]
public class PruneUnreachableDeclarationsTests {
  private const string Source = """
    module Shared {
      datatype D = A | B(n: nat, next: D)
      function Size(d: D): nat {
        match d
        case A => 0
        case B(_, next) => 1 + Size(next)
      }
      function Unused(d: D): nat { 7 }
      opaque function Hidden(): int { 1 }
      const K := Size(B(2, A)) + 1
      type Small = x: int | 0 <= x < 10 witness 3
      newtype Byte = x: int | 0 <= x < 256
      datatype Unreached = U(x: int)
      trait T extends object {
        function F(): int
      }
      class C extends T {
        var count: int
        constructor () { }
        function F(): int { 3 }
      }
      trait Lonely extends object { }
      class Other extends Lonely { }
      lemma SizeOfB(d: D)
        requires d.B?
        ensures Size(d) > 0
      { }
    }

    module Leaf {
      import Shared
      lemma Constant() ensures Shared.K == 2 { }
      lemma Subset(s: Shared.Small) ensures s < 10 { }
      lemma Newtype(b: Shared.Byte) ensures b as int < 256 { }
      lemma CallsLemma(d: Shared.D) requires d.B? ensures Shared.Size(d) > 0 { Shared.SizeOfB(d); }
      lemma Override(t: Shared.T) requires t is Shared.C ensures t.F() == 3 { }
    }
    """;

  // Declared by the full translation of Leaf, not reached by Leaf: an unused function, an opaque function and its
  // reveal constant, a datatype, and a class with its trait (whose parent axioms AddTraitParentAxioms emits).
  private static readonly string[] Unreached = [
    "Shared.__default.Unused", "Shared.__default.Hidden", "reveal_Shared._default.Hidden", "Shared.Unreached",
    "Tclass.Shared.Lonely", "Tclass.Shared.Other"
  ];

  // Reached by Leaf: through a reference, (C.F) only through the override of T.F, which Leaf names, or (the
  // field C.count, which Leaf never names) with its class.
  private static readonly string[] Reached = [
    "Shared.__default.Size", "Shared.__default.K", "Tclass.Shared.Small", "Tclass.Shared.Byte",
    "Call$$Shared.__default.SizeOfB", "Shared.T.F", "Shared.C.F", "Tclass.Shared.D", "Shared.C.count"
  ];

  [Fact]
  public void OptionIsRegisteredAndOffByDefault() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.False(options.Get(CommonOptionBag.PruneUnreachableDeclarations));
    OptionRegistry.CheckOptionsAreKnown([CommonOptionBag.PruneUnreachableDeclarations]);
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task PrunesOnlyWhatTheModuleCannotReach(bool refresh) {
    var program = await Resolve(refresh);
    var leaf = program.RawModules().Single(m => m.Name == "Leaf");
    var full = Translate(program, leaf, false);
    var pruned = Translate(program, leaf, true);
    foreach (var name in Unreached) {
      Assert.Contains(name, full);
      Assert.DoesNotContain(name, pruned);
    }
    foreach (var name in Reached) {
      Assert.Contains(name, full);
      Assert.Contains(name, pruned);
    }
    // Every declaration of the pruned translation is one of the full translation's, up to the numbering of
    // assertion identifiers, which are drawn in order: the option only drops declarations.
    var declarations = Declarations(full).ToHashSet();
    Assert.All(Declarations(pruned), declaration => Assert.Contains(declaration, declarations));
    Assert.True(Declarations(pruned).Count() < declarations.Count);
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task TheTargetModuleItselfIsNeverPruned(bool refresh) {
    var program = await Resolve(refresh);
    var shared = program.RawModules().Single(m => m.Name == "Shared");
    Assert.Equal(Declarations(Translate(program, shared, false)), Declarations(Translate(program, shared, true)));
  }

  private static string Translate(Microsoft.Dafny.Program program, ModuleDefinition module, bool prune) {
    program.Options.Set(CommonOptionBag.PruneUnreachableDeclarations, prune);
    var generator = new BoogieGenerator(program.Reporter, new ProofDependencyManager(), new(program.Options));
    return ModuleTranslationCache.Emit(generator.DoTranslation(program, module), program.Options);
  }

  private static IEnumerable<string> Declarations(string text) {
    text = Regex.Replace(text, "\"id[A-Za-z0-9]*_[0-9]+\"", "\"id\"");
    text = Regex.Replace(text, "^//.*$", "", RegexOptions.Multiline);
    return Regex.Split(text, @"\n(?=(?:hideable axiom|axiom|function|const|type|procedure|implementation|var)\b)")
      .Select(chunk => chunk.Trim()).Where(chunk => chunk.Length > 0);
  }

  private static async Task<Microsoft.Dafny.Program> Resolve(bool refresh) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.TypeSystemRefresh, refresh);
    var reporter = new BatchErrorReporter(options);
    var parsed = await ProgramParser.Parse(Source, new Uri("untitled:prune-unreachable-declarations.dfy"), reporter);
    await new ProgramResolver(parsed.Program).Resolve(default);
    Assert.False(reporter.HasErrors, string.Join("\n", reporter.AllMessages.Select(m => m.Message)));
    return parsed.Program;
  }
}
