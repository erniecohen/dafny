using System.Collections;
using System.Reflection;
using Microsoft.Dafny;
using Microsoft.Dafny.Caching;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Resolver;

/// <summary>
/// --in-place-translation (https://github.com/erniecohen/dafny/issues/709): a translation given
/// the state of its copy in place must be the copy, node for node, without the copy.
/// </summary>
[Collection("Cardinality resolution")]
public class InPlaceTranslationTests {
  [Fact]
  public void OptionIsRegisteredAndOffByDefault() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.False(options.Get(CommonOptionBag.InPlaceTranslation));
    OptionRegistry.CheckOptionsAreKnown([CommonOptionBag.InPlaceTranslation]);
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task InPlaceTranslationIsTheCopyWithoutCopying(bool refresh) {
    var program = await Resolve(refresh);
    var module = program.RawModules().Single(m => m.Name == "Client");
    var expectedManager = new ProofDependencyManager();
    var expected = new BoogieGenerator(program.Reporter, expectedManager, new(program.Options)).DoTranslation(program, module);
    var text = ModuleTranslationCache.Emit(expected, program.Options);
    // Before preparation, which changes the graph.
    var identities = Identities(expected);
    var commands = await HistoryFreeTranslationTests.CaptureCommands(program, expected);

    program.Options.Set(CommonOptionBag.InPlaceTranslation, true);
    var actualManager = new ProofDependencyManager();
    var generator = new BoogieGenerator(program.Reporter, actualManager, new(program.Options));
    var actual = generator.DoTranslation(program, module);
    Assert.NotEmpty(actual.TopLevelDeclarations);
    Assert.Equal(text, ModuleTranslationCache.Emit(actual, program.Options));
    Assert.Equal(expectedManager.ProofDependenciesById.Keys.Order(), actualManager.ProofDependenciesById.Keys.Order());
    // The copy's node identities: drawn in the copier's traversal order, one for each node.
    Assert.Equal(identities, Identities(actual));
    Assert.Equal(commands, await HistoryFreeTranslationTests.CaptureCommands(program, actual));
  }

  [Fact]
  public void RefreshesStaleHashesAndRehashesCollections() {
    // A stale cached hash: an immutable identifier whose declaration resolution binds after construction.
    Bpl.IdentifierExpr Stale(Bpl.Variable variable) => Bind(new Bpl.IdentifierExpr(Bpl.Token.NoToken, variable.Name, immutable: true), variable);
    (Bpl.Program Graph, Bpl.IdentifierExpr Key, Bpl.IdentifierExpr Member) Build() {
      var variable = new Bpl.Constant(Bpl.Token.NoToken, new Bpl.TypedIdent(Bpl.Token.NoToken, "c", Bpl.Type.Int));
      var key = Stale(variable);
      var member = Stale(variable);
      var set = new HashSet<object> { member };
      var graph = new Bpl.Program();
      graph.AddTopLevelDeclaration(variable);
      graph.AddTopLevelDeclaration(new Bpl.Axiom(Bpl.Token.NoToken, Bpl.Expr.True, null,
        new Bpl.QKeyValue(Bpl.Token.NoToken, "set", [set], null)));
      graph.DeclarationDependencies = new Dictionary<object, List<object>> { [key] = [variable] };
      Assert.NotEqual(key.ComputeHashCode(), key.GetHashCode());
      return (graph, key, member);
    }

    var (source, _, _) = Build();
    Assert.True(BoogieSnapshotCloner.TryClone(source, out var copy, out var reason), reason);
    var (graph, key, member) = Build();
    Assert.True(BoogieSnapshotCloner.TryRefreshInPlace(graph));
    Assert.Equal(key.ComputeHashCode(), key.GetHashCode());
    Assert.Equal(member.ComputeHashCode(), member.GetHashCode());
    Assert.True(graph.DeclarationDependencies.ContainsKey(key));
    var set = (HashSet<object>)graph.Axioms.Single().Attributes.Params.Single();
    // A lookup, under the member's refreshed hash, not an enumeration.
    Assert.True(set.Contains(member));
    Assert.Equal(Identities(copy!), Identities(graph));
  }

  [Fact]
  public void FailureRestoresTheGraphWhereTheCopierFails() {
    (Bpl.Program Graph, Bpl.IdentifierExpr Key) Build() {
      var variable = new Bpl.Constant(Bpl.Token.NoToken, new Bpl.TypedIdent(Bpl.Token.NoToken, "c", Bpl.Type.Int));
      var key = Bind(new Bpl.IdentifierExpr(Bpl.Token.NoToken, variable.Name, immutable: true), variable);
      var graph = new Bpl.Program();
      graph.AddTopLevelDeclaration(variable);
      graph.DeclarationDependencies = new Dictionary<object, List<object>> { [key] = [variable] };
      // An object of no Boogie type, after the nodes above: neither copy nor refresh supports it.
      graph.AddTopLevelDeclaration(new Bpl.Axiom(Bpl.Token.NoToken, Bpl.Expr.True, null,
        new Bpl.QKeyValue(Bpl.Token.NoToken, "unsupported", [new System.Text.StringBuilder()], null)));
      return (graph, key);
    }
    Assert.False(BoogieSnapshotCloner.TryClone(Build().Graph, out _, out _));
    var (graph, key) = Build();
    var ids = Nodes(graph).Select(n => n.UniqueId).ToList();
    var hash = key.GetHashCode();
    Assert.False(BoogieSnapshotCloner.TryRefreshInPlace(graph));
    Assert.Equal(ids, Nodes(graph).Select(n => n.UniqueId).ToList());
    Assert.Equal(hash, key.GetHashCode());
    Assert.True(graph.DeclarationDependencies.ContainsKey(key));
  }

  private static Bpl.IdentifierExpr Bind(Bpl.IdentifierExpr expression, Bpl.Variable variable) {
    typeof(Bpl.IdentifierExpr).GetField("_Decl", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(expression, variable);
    return expression;
  }

  /// <summary>Each node's type and identity, relative to the first node's, in first-visit order.</summary>
  private static List<(string Type, int Offset)> Identities(Bpl.Program graph) {
    var nodes = Nodes(graph);
    return nodes.Select(n => (n.GetType().FullName!, n.UniqueId - nodes[0].UniqueId)).ToList();
  }

  /// <summary>The graph's nodes, each once, in a depth-first order over all instance fields.</summary>
  private static List<Bpl.Absy> Nodes(Bpl.Program graph) {
    var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
    var nodes = new List<Bpl.Absy>();
    void Visit(object? value) {
      if (value == null || value is string || value is Bpl.IToken || value is System.Type || value is Uri) { return; }
      var type = value.GetType();
      if (type.IsPrimitive || type.IsEnum || ReferenceEquals(value, Bpl.Expr.True) || ReferenceEquals(value, Bpl.Expr.False) ||
          value is Bpl.BasicType or Bpl.BvType || !seen.Add(value)) {
        return;
      }
      if (value is IDictionary dictionary) {
        foreach (DictionaryEntry entry in dictionary) { Visit(entry.Key); Visit(entry.Value); }
        return;
      }
      if (value is IEnumerable items) {
        foreach (var item in items) { Visit(item); }
        return;
      }
      if (type.Assembly != typeof(Bpl.Program).Assembly) { return; }
      if (value is Bpl.Absy node) { nodes.Add(node); }
      for (var current = type; current != null; current = current.BaseType) {
        foreach (var field in current.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic |
                                                BindingFlags.DeclaredOnly)) {
          if (!field.FieldType.IsPrimitive) { Visit(field.GetValue(value)); }
        }
      }
    }
    Visit(graph);
    return nodes;
  }

  private static async Task<Microsoft.Dafny.Program> Resolve(bool refresh) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.TypeSystemRefresh, refresh);
    var reporter = new BatchErrorReporter(options);
    var parsed = await ProgramParser.Parse(HistoryFreeTranslationTests.Units,
      new Uri("untitled:in-place-translation.dfy"), reporter);
    await new ProgramResolver(parsed.Program).Resolve(default);
    Assert.False(reporter.HasErrors, string.Join("\n", reporter.AllMessages.Select(m => m.Message)));
    return parsed.Program;
  }
}
