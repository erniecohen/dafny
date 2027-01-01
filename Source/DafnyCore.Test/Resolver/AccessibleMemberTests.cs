using Microsoft.Dafny;

namespace DafnyCore.Test.Resolver;

[Collection("Cardinality resolution")]
public class AccessibleMemberTests {
  private static LiteralModuleDecl Module(string name) {
    var definition = new ModuleDefinition(Token.NoToken, new Name(Token.NoToken, name), [],
      ModuleKindEnum.Concrete, false, null, null, null);
    return new LiteralModuleDecl(DafnyOptions.Default, definition, null, Guid.Empty);
  }

  private static AccessibleMember Through(string name, AccessibleMember rest, bool isRevealed = true) =>
    new(new AccessibleMember.Step(Module(name)), rest, isRevealed);

  private static string Text(AccessibleMember member) =>
    string.Join(".", member.AccessPath.Select(segment => segment.Name)) + (member.IsRevealed ? "" : " (provided)");

  [Fact]
  public void PathsShareTheirTails() {
    var tail = Through("Inner", new AccessibleMember(null, null, true));
    var first = Through("First", tail);
    var second = Through("Second", tail, false);
    Assert.Same(tail, first.Rest);
    Assert.Same(tail, second.Rest);
    Assert.Equal("First.Inner", Text(first));
    Assert.Equal("Second.Inner (provided)", Text(second));
    Assert.Equal("Inner", Text(tail));
    Assert.Empty(new AccessibleMember(null, null, true).AccessPath);
  }

  [Fact]
  public void EachUseHasItsOwnNameExpressions() {
    var box = new ClassDecl(Token.NoToken, new Name(Token.NoToken, "Box"), null,
      [new TypeParameter(Token.NoToken, new Name(Token.NoToken, "T"), TPVarianceSyntax.NonVariant_Strict)], Module("M").ModuleDef, [], [], false);
    var member = new AccessibleMember(new AccessibleMember.Step(box), null, true);
    var first = member.AccessPath.Single();
    var second = member.AccessPath.Single();
    Assert.NotSame(first, second);
    Assert.NotSame(first.OptTypeArguments, second.OptTypeArguments);
    var argument = Assert.Single(first.OptTypeArguments!);
    Assert.IsType<IntType>(argument);
    Assert.NotSame(argument, Assert.Single(second.OptTypeArguments!));
    Assert.Same(box.Origin, first.Origin);
  }

  [Fact]
  public void ARenamedDeclarationKeepsItsPath() {
    var module = Module("Before");
    var member = new AccessibleMember(new AccessibleMember.Step(module), null, true);
    module.NameNode = new Name(Token.NoToken, "After");
    Assert.Equal("After", module.Name);
    Assert.Equal("Before", Text(member));
  }

  [Fact]
  public void LongPathsNeedNoRecursion() {
    var member = new AccessibleMember(null, null, true);
    for (var i = 0; i < 20000; i++) {
      member = Through("M", member);
    }
    Assert.Equal(20000, member.AccessPath.Count());
  }

  private const string Diamond = """
    module Leaf {
      export Hidden provides Value, Other
      export Visible reveals Value, Other
      function Value(): int { 7 }
      function Other(): int { 8 }
    }
    module Left { import L = Leaf`Hidden }
    module Right { import L = Leaf`Visible }
    module Top {
      import A = Left
      import B = Right
      import C = Right
      lemma Seven() ensures B.L.Value() == 7 {}
    }
    module RevealedFirst {
      import B = Right
      import A = Left
    }
    module OnlyProvided {
      import A = Left
      import AlsoA = Left
    }
    """;

  private static async Task<Microsoft.Dafny.Program> Resolve(string source, Action<DafnyOptions>? configure = null) {
    Microsoft.Dafny.Type.ResetScopes();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.DefaultFunctionOpacity, CommonOptionBag.DefaultFunctionOpacityOptions.AutoRevealDependencies);
    configure?.Invoke(options);
    var reporter = new BatchErrorReporter(options);
    var parsed = await ProgramParser.Parse(source, new Uri("untitled:accessible-members.dfy"), reporter);
    await new ProgramResolver(parsed.Program).Resolve(CancellationToken.None);
    Assert.Empty(reporter.AllMessagesByLevel[ErrorLevel.Error]);
    return parsed.Program;
  }

  private static AccessibleMember Entry(Microsoft.Dafny.Program program, string module, string declaration) =>
    program.RawModules().Single(m => m.Name == module).AccessibleMembers.Single(entry => entry.Key.Name == declaration).Value;

  [Fact]
  public async Task TheFirstPathIsKeptUnlessALaterOneReveals() {
    var program = await Resolve(Diamond);
    Assert.Equal("L._default (provided)", Text(Entry(program, "Left", "Value")));
    Assert.Equal("L._default", Text(Entry(program, "Right", "Value")));
    Assert.Equal("B.L._default", Text(Entry(program, "Top", "Value")));
    Assert.Equal("B.L._default", Text(Entry(program, "RevealedFirst", "Value")));
    Assert.Equal("A.L._default (provided)", Text(Entry(program, "OnlyProvided", "Value")));
    Assert.Equal("_default", Text(Entry(program, "Top", "Seven")));
  }

  [Fact]
  public async Task AnImportStoresOneStepAndSharesTheImportedPaths() {
    var program = await Resolve(Diamond);
    var value = Entry(program, "Top", "Value");
    Assert.Same(value.First, Entry(program, "Top", "Other").First);
    Assert.Same(Entry(program, "Right", "Value"), value.Rest);
    Assert.Same(Entry(program, "Leaf", "Value"), value.Rest!.Rest);
  }

  [Fact]
  public async Task PathsThroughCircularImportsAreFinite() {
    var program = await Resolve("""
      module First { import Second function F(n: nat): nat { if n == 0 then 0 else Second.G(n - 1) } }
      module Second { import Third import First function G(n: nat): nat { First.F(n) } }
      module Third { import First function H(): nat { First.F(0) } }
      """, options => {
      options.Set(CommonOptionBag.RecursiveModules, true);
      options.Set(CommonOptionBag.MemberInvariants, true);
      options.Set(CommonOptionBag.TypeSystemRefresh, true);
    });
    Assert.Equal("First._default", Text(Entry(program, "Second", "F")));
    Assert.Equal("Second._default", Text(Entry(program, "First", "G")));
    Assert.Equal("Second.Third._default", Text(Entry(program, "First", "H")));
    Assert.Equal("First.Second._default", Text(Entry(program, "Third", "G")));
  }

  /// <summary>The snapshot of a module refers to the paths of the modules it imports.</summary>
  [Theory]
  [InlineData(0)]
  [InlineData(2)]
  public async Task SharedPathsSurviveThePersistentResolutionCache(int threads) {
    var directory = Path.Combine(Path.GetTempPath(), Guid.NewGuid().ToString());
    Directory.CreateDirectory(directory);
    try {
      foreach (var phase in new[] { "cold", "warm" }) {
        var profile = Path.Combine(directory, phase + ".jsonl");
        var program = await Resolve(Diamond, options => {
          options.Set(CommonOptionBag.TypeSystemRefresh, true);
          options.Set(CommonOptionBag.ResolutionThreads, threads);
          options.Set(CommonOptionBag.VerificationCache, Path.Combine(directory, "cache"));
          options.Set(CommonOptionBag.ResolutionCache, true);
          options.Set(CommonOptionBag.ResolutionCacheCheck, true);
          options.Set(CommonOptionBag.PipelineProfile, profile);
        });
        var states = File.ReadAllLines(profile).Select(line => {
          using var document = System.Text.Json.JsonDocument.Parse(line);
          return document.RootElement.Clone();
        }).Where(entry => entry.TryGetProperty("stage", out var stage) && stage.GetString() == "resolve.snapshot")
          .Select(entry => entry.GetProperty("state").GetString()!).ToArray();
        Assert.NotEmpty(states);
        if (phase == "warm") {
          Assert.All(states, state => Assert.StartsWith("hit (checked ", state));
        }
        var value = Entry(program, "Top", "Value");
        Assert.Equal("B.L._default", Text(value));
        Assert.Same(Entry(program, "Right", "Value"), value.Rest);
      }
    } finally {
      Microsoft.Dafny.Type.ResetScopes();
      try { Directory.Delete(directory, true); } catch (IOException) { /* Windows retains profile writers. */ }
    }
  }
}
