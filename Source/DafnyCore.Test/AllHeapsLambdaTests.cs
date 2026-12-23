// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using DafnyCore.Test.Resolver.Cardinality;
using Microsoft.Dafny;
using DafnyType = Microsoft.Dafny.Type;

namespace DafnyCore.Test;

[Collection("Cardinality resolution")]
public class AllHeapsLambdaTests {
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task ArrayLengthsRetainReceiverRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> {
        var x: int
        var n: nat
        var value: T
        var arrayField: array<T>
        constructor(v: T, a: array<T>) { value := v; arrayField := a; }
      }
      datatype Named = Named(Length: int)
      function Heap(c: Cell<int>): array<int> reads c { c.arrayField }
      function Length(c: Cell<int>, a: array<int>): () ~> int { () reads c => c.x + a.Length }
      function Matrix(c: Cell<int>, a: array2<int>): () ~> int { () reads c => c.x + a.Length0 + a.Length1 }
      function Cube(c: Cell<int>, a: array3<int>): () ~> int { () reads c => c.x + a.Length0 + a.Length1 + a.Length2 }
      function Generic<T>(c: Cell<T>, a: array<T>): () ~> int { () reads c => c.x + a.Length }
      function Formal<T>(c: Cell<T>): array<T> ~> int { (a: array<T>) reads c => c.x + a.Length }
      function Nullable<T>(c: Cell<T>, a: array?<T>): () ~> int { () requires a != null reads c => c.x + a.Length }
      function UnguardedNull(c: Cell<int>, a: array?<int>): () ~> int { () reads c => c.x + a.Length }
      function Reference(c: Cell<int>, a: array<Cell<int>>): () ~> int { () reads c => c.x + a.Length }
      function Subset(c: Cell<int>, a: array<nat>): () ~> int { () reads c => c.x + a.Length }
      function Conditional(c: Cell<int>, a: array<int>, b: array<int>): () ~> int {
        () reads c => (if c.x > 0 then a else b).Length
      }
      function Sequence(c: Cell<int>, arrays: seq<array<int>>): () ~> int {
        () requires 0 <= c.x < |arrays| reads c => arrays[c.x].Length
      }
      function Range(c: Cell<int>, a: array<int>): () ~> int { () requires c.x > a.Length reads c => c.x }
      function Frame(c: Cell<int>, a: array<int>): () ~> int { () reads (if a.Length > 0 then {c} else {}) => 0 }
      function Mutable(c: Cell<int>): () ~> int { () reads c => c.arrayField.Length }
      function Refined(c: Cell<int>, a: array<int>): () ~> int { () reads c => c.n + a.Length }
      function GenericField<T>(c: Cell<T>): () ~> int { () reads c => c.arrayField.Length }
      function HeapCall(c: Cell<int>): () ~> int { () reads c => Heap(c).Length }
      function Higher(c: Cell<int>, f: () -> array<int>): () ~> int { () reads c => f().Length }
      twostate function Previous(c: Cell<int>, a: array<int>): () ~> int { () reads c => old(a.Length) + c.x }
      function NotArray(c: Cell<int>, n: Named): () ~> int { () reads c => n.Length + c.x }
      function Elements(c: Cell<int>, a: array<int>): () ~> int { () reads c, a => a[0] + c.x }
      function MatrixElements(c: Cell<int>, a: array2<int>): () ~> int { () reads c, a => a[0, 0] + c.x }
      function Floor(c: Cell<int>, r: real): () ~> int { () reads c => r.Floor + c.x }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(23, functions.Count);
    foreach (var function in functions) {
      // NotArray qualifies independently through the datatype-destructor rule;
      // the array-length selector itself still uses the resolved built-in identity.
      var expected = function.Name is "Length" or "Matrix" or "Cube" or "Generic" or "Formal" or "Nullable" or
        "UnguardedNull" or "Reference" or "Subset" or "Conditional" or "Sequence" or "Range" or "Frame" or "NotArray";
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count == 0) {
        continue;
      }
      var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
        new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(
        Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task BitvectorEligibilityRetainsRefinementsAndOriginalFieldTypes(bool refresh) {
    var source = """
      type Byte = bv8
      type Nonzero = n: bv8 | n != 0 witness 1
      newtype Wrapped = n: bv8 | n != 0 witness 1
      class Bits<T> {
        var plain: bv8
        var zero: bv0
        var alias: Byte
        var refined: Nonzero
        var wrapped: Wrapped
        var generic: T
        constructor(v: T) { generic := v; }
      }
      function Plain(c: Bits<bv8>): () ~> bv8 { () reads c => c.plain + 1 }
      function Zero(c: Bits<bv8>): () ~> bv0 { () reads c => c.zero + 0 }
      function Alias(c: Bits<bv8>): () ~> bv8 { () reads c => c.alias + 1 }
      function Refined(c: Bits<bv8>): () ~> bv8 { () reads c => c.refined + 1 }
      function WrappedField(c: Bits<bv8>): () ~> Wrapped { () reads c => c.wrapped }
      function Instantiated(c: Bits<bv8>): () ~> bv8 { () reads c => c.generic + 1 }
      function Generic<T>(c: Bits<T>): () ~> T { () reads c => c.generic }
      """;
    // The legacy resolver only supports numeric newtype bases.
    if (!refresh) {
      source = source.Replace("newtype Wrapped = n: bv8", "newtype Wrapped = n: int");
    }
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync(source, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(function.Name is "Plain" or "Alias",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> {
            [function.TypeArgs.Single()] = new BitvectorType(program.Options, 8)
          });
        var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
      }
    }
    Assert.Equal(7, functions.Count);
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task EligibilityRetainsSourceSignatures(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> { var x: int
        var n: nat
        var value: T
        constructor(v: T) { value := v; } }
      function Scalar(n: int): int { n+1 }
      function Identity<T>(t: T): T { t }
      function Consume<T>(t: T): int { 0 }
      function PureReference(c: Cell<int>): int { 0 }
      function Heap(c: Cell<int>): int reads c { c.x }
      function Plain(c: Cell<int>): () ~> int { () reads c => Scalar(c.x) }
      function Refined(c: Cell<int>): () ~> int { () reads c => c.n }
      function Reference(c: Cell<int>): () ~> int { () reads c => Heap(c) }
      function GenericField<T>(c: Cell<T>): () ~> T { () reads c => c.value }
      function GenericCall<T>(c: Cell<int>, t: T): () ~> T { () reads c => Identity(t) }
      function GenericFormal<T>(c: Cell<int>): T ~> int { (t: T) reads c => Consume(t) }
      function ReferenceSignature(c: Cell<int>): () ~> int { () reads c => PureReference(c) }
      function InfiniteReads(): iset<Cell<int>> ~> int { (cs: iset<Cell<int>>) reads cs => 0 }
      function FiniteReads(): set<Cell<int>> ~> int { (cs: set<Cell<int>>) reads cs => 0 }
      function SequenceReads(): seq<Cell<int>> ~> int { (cs: seq<Cell<int>>) reads cs => 0 }
      ghost function Binder(c: Cell<int>): () ~> bool { () reads c => forall i: int :: i == i }
      ghost function RefinedBinder(c: Cell<int>, xs: seq<int>): () ~> bool {
        () reads c => forall i | 0 <= i < |xs| :: xs[i] >= c.n
      }
      ghost function HeapCallBinder(c: Cell<int>, xs: seq<int>): () ~> bool {
        () reads c => forall i | 0 <= i < |xs| :: xs[i] >= Heap(c)
      }
      function Higher(c: Cell<int>, f: int -> int): () ~> int { () reads c => f(c.x) }
      twostate function Previous(c: Cell<int>): () ~> int { () reads c => old(c.x) }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      // Issue 703: an iset frame is selected, under its heap-independent finiteness witness.
      Assert.Equal(function.Name is "Plain" or "FiniteReads" or "InfiniteReads" or "SequenceReads" or "Binder",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count == 0) {
        continue;
      }
      // Instantiating T with int must not newly enable generic fields or calls.
      var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
        new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
      var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
      Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    }
    Assert.Equal(15, functions.Count);
  }

  [Theory]
  [InlineData(false, false, false)]
  [InlineData(false, false, true)]
  [InlineData(false, true, false)]
  [InlineData(false, true, true)]
  [InlineData(true, false, false)]
  [InlineData(true, false, true)]
  [InlineData(true, true, false)]
  [InlineData(true, true, true)]
  public async Task QuantifiersRetainSourceBounds(bool refresh, bool noReferences, bool existential) {
    var characteristic = noReferences ? "(!new)" : "";
    var kind = existential ? "exists" : "forall";
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync($$"""
      class Cell { var x: int }
      ghost function F<T{{characteristic}}>(c: Cell, values: seq<T>): () ~> bool {
        () reads c => {{kind}} t: T | t in values :: c.x > 0
      }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var function = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>().Single();
    var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
    Assert.Equal(noReferences, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
    var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
      new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
    var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
    // Substituting int for an unrestricted T cannot grant an unchecked permission.
    Assert.Equal(noReferences, BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    var quantifier = Assert.IsAssignableFrom<QuantifierExpr>(instantiated.Body.Resolved);
    Assert.Same(DafnyType.Int, quantifier.BoundVars.Single().Type);
    // Missing or incomplete metadata is not a proof of allocation independence.
    var bounds = quantifier.Bounds;
    quantifier.Bounds = null;
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    quantifier.Bounds = [];
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    quantifier.Bounds = bounds;
  }

  [Theory]
  [InlineData(false, false, "set")]
  [InlineData(false, false, "iset")]
  [InlineData(false, false, "map")]
  [InlineData(false, false, "imap")]
  [InlineData(false, true, "set")]
  [InlineData(false, true, "iset")]
  [InlineData(false, true, "map")]
  [InlineData(false, true, "imap")]
  [InlineData(true, false, "set")]
  [InlineData(true, false, "iset")]
  [InlineData(true, false, "map")]
  [InlineData(true, false, "imap")]
  [InlineData(true, true, "set")]
  [InlineData(true, true, "iset")]
  [InlineData(true, true, "map")]
  [InlineData(true, true, "imap")]
  public async Task ComprehensionsRetainSourceBounds(bool refresh, bool noReferences, string kind) {
    var characteristic = noReferences ? "(!new)" : "";
    var isMap = kind is "map" or "imap";
    var result = isMap ? $"{kind}<T, int>" : $"{kind}<T>";
    var image = isMap ? "t := c.x" : "t";
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync($$"""
      class Cell { var x: int
        var n: nat }
      ghost function F<T{{characteristic}}>(c: Cell, values: seq<T>): () ~> {{result}} {
        () reads c => {{kind}} t: T | t in values && c.x > 0 :: {{image}}
      }
      ghost function Refined(c: Cell, values: seq<int>): () ~> {{kind}}<{{(isMap ? "int, int" : "int")}}> {
        () reads c => {{kind}} t: int | t in values :: {{(isMap ? "t := c.n" : "c.n")}}
      }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>().ToList();
    var function = functions.Single(function => function.Name == "F");
    var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
    Assert.Equal(noReferences, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
    var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
      new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
    var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
    Assert.Equal(noReferences, BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    var comprehension = Assert.IsAssignableFrom<ComprehensionExpr>(instantiated.Body.Resolved);
    Assert.Same(DafnyType.Int, comprehension.BoundVars.Single().Type);
    var bounds = comprehension.Bounds;
    comprehension.Bounds = null;
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    comprehension.Bounds = [];
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
    comprehension.Bounds = bounds;
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
      Assert.IsType<LambdaExpr>(functions.Single(function => function.Name == "Refined").Body!.Resolved)));
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task SequenceFramesRetainChildRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> { var x: int
        var n: nat
        var value: T
        var objects: seq<Cell<T>>
        constructor(v: T) { value := v; } }
      function Identity<T>(t: T): T { t }
      function Sequence(): seq<Cell<int>> ~> int { (cs: seq<Cell<int>>) reads cs => 0 }
      function Display(c: Cell<int>): () ~> int { () reads [c] => c.x }
      function Slice(c: Cell<int>): () ~> int { () reads [c][..1] => c.x }
      function Conditional(c: Cell<int>, d: Cell<int>, b: bool): () ~> int {
        () reads (if b then [c] else [d]) => if b then c.x else d.x
      }
      function Refined(c: Cell<int>): () ~> int { () reads [c] => c.n }
      function MutableFrame(c: Cell<int>): () ~> int { () reads c.objects => 0 }
      function GenericField<T>(c: Cell<T>): () ~> T { () reads [c] => c.value }
      function GenericCall<T>(cs: seq<Cell<T>>, t: T): () ~> T { () reads cs => Identity(t) }
      ghost function Infinite(): iset<Cell<int>> ~> int { (cs: iset<Cell<int>>) reads cs => 0 }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(9, functions.Count);
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(function.Name is "Sequence" or "Display" or "Slice" or "Conditional" or "Infinite",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
          Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
      }
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task MultisetFramesRetainChildRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> { var x: int
        var n: nat
        var value: T
        var objects: seq<Cell<T>>
        var bag: multiset<Cell<T>>
        constructor(v: T) { value := v; } }
      function Identity<T>(t: T): T { t }
      function Formal(): multiset<Cell<int>> ~> int { (m: multiset<Cell<int>>) reads m => 0 }
      function Display(c: Cell<int>): () ~> int { () reads multiset{c, c} => c.x }
      function Sequence(c: Cell<int>): () ~> int { () reads multiset([c]) => c.x }
      function Set(c: Cell<int>): () ~> int { () reads multiset({c}) => c.x }
      function Refined(c: Cell<int>): () ~> int { () reads multiset{c} => c.n }
      function MutableFrame(c: Cell<int>): () ~> int { () reads c.bag => 0 }
      function MutableConversion(c: Cell<int>): () ~> int { () reads multiset(c.objects) => 0 }
      function GenericField<T>(c: Cell<T>): () ~> T { () reads multiset{c} => c.value }
      function GenericCall<T>(cs: seq<Cell<T>>, t: T): () ~> T { () reads multiset(cs) => Identity(t) }
      ghost function Infinite(): iset<Cell<int>> ~> int { (cs: iset<Cell<int>>) reads cs => 0 }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(10, functions.Count);
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(function.Name is "Formal" or "Display" or "Sequence" or "Set" or "Infinite",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
          Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
      }
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task MapProjectionsRetainReceiverRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> {
        var x: int
        var n: nat
        var value: T
        var table: map<int, int>
        constructor(v: T) { value := v; }
      }
      datatype Named = Named(Keys: int)
      function Heap(c: Cell<int>): int reads c { c.x }
      function Keys(c: Cell<int>): () ~> set<int> { () reads c => map[c.x := 0].Keys }
      function Values(c: Cell<int>): () ~> set<int> { () reads c => map[0 := c.x].Values }
      function Items(c: Cell<int>): () ~> set<(int, int)> { () reads c => map[0 := c.x].Items }
      ghost function IKeys(c: Cell<int>): () ~> iset<int> { () reads c => imap[c.x := 0].Keys }
      ghost function IValues(c: Cell<int>): () ~> iset<int> { () reads c => imap[0 := c.x].Values }
      ghost function IItems(c: Cell<int>): () ~> iset<(int, int)> { () reads c => imap[0 := c.x].Items }
      function Generic<T>(c: Cell<T>, t: T): () ~> set<T> { () reads c => map[c.x := t].Values }
      function Reference(c: Cell<int>): () ~> set<Cell<int>> { () reads c => map[0 := c].Values }
      function Nested(c: Cell<int>): () ~> set<set<int>> { () reads c => map[0 := map[c.x := 0].Keys].Values }
      function Range(c: Cell<int>): () ~> int { () requires c.x in map[c.x := 0].Keys reads c => c.x }
      function Frame(c: Cell<int>): () ~> int { () reads map[c := 0].Keys => c.x }
      function Mutable(c: Cell<int>): () ~> set<int> { () reads c => c.table.Keys }
      function Refined(c: Cell<int>): () ~> set<int> { () reads c => map[c.n := 0].Keys }
      function GenericField<T>(c: Cell<T>): () ~> set<T> { () reads c => map[0 := c.value].Values }
      function HeapCall(c: Cell<int>): () ~> set<int> { () reads c => map[Heap(c) := 0].Keys }
      function Higher(c: Cell<int>, f: int -> int): () ~> set<int> { () reads c => map[f(c.x) := 0].Keys }
      twostate function Previous(c: Cell<int>): () ~> set<int> { () reads c => map[old(c.x) := 0].Keys }
      function NotMap(c: Cell<int>, n: Named): () ~> int { () reads c => n.Keys + c.x }
      function ArrayLength(c: Cell<int>, a: array<int>): () ~> int { () reads c => a.Length + c.x }
      function Floor(c: Cell<int>, r: real): () ~> int { () reads c => r.Floor + c.x }
      ghost function InfiniteFrame(c: Cell<int>): () ~> int { () reads imap[c := 0].Keys => c.x }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(21, functions.Count);
    foreach (var function in functions) {
      // The datatype-child rule independently admits the ordinary destructor named
      // Keys in NotMap; its spelling does not make it a map projection. ArrayLength
      // independently qualifies through the built-in dimension rule.
      var expected = function.Name is "Keys" or "Values" or "Items" or "IKeys" or "IValues" or "IItems" or
        "Generic" or "Reference" or "Nested" or "Range" or "Frame" or "NotMap" or "ArrayLength" or
        // Issue 703: an iset frame is selected.
        "InfiniteFrame";
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count == 0) {
        continue;
      }
      var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
        new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(
        Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task CollectionUpdatesRetainChildRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> {
        var x: int
        var refined: nat
        var values: seq<int>
        var table: map<int, int>
        var generic: T
        constructor(v: T) { generic := v; }
      }
      function Read(c: Cell<int>): int reads c { c.x }
      function Sequence(c: Cell<int>): () ~> seq<int> { () reads c => [0][0 := c.x] }
      function Map(c: Cell<int>): () ~> map<int, int> { () reads c => map[0 := 0][0 := c.x] }
      ghost function InfiniteMap(c: Cell<int>): () ~> imap<int, int> { () reads c => imap[0 := 0][0 := c.x] }
      function Multiset(c: Cell<int>): () ~> multiset<int> { () requires c.x >= 0 reads c => multiset{0}[0 := c.x] }
      function Generic<T>(c: Cell<int>, t: T): () ~> seq<T> { () reads c => [t][0 := t] }
      function Reference(c: Cell<int>, d: Cell<int>): () ~> seq<Cell<int>> { () reads c => [c][0 := d] }
      function Index(c: Cell<int>): () ~> seq<int> { () requires c.x == 0 reads c => [0][c.x := 1] }
      function Range(c: Cell<int>): () ~> int { () requires [true][0 := c.x > 0][0] reads c => c.x }
      function Frame(c: Cell<int>): () ~> int { () reads [c][0 := c] => c.x }
      function UnsafeBase(c: Cell<int>): () ~> seq<int> { () reads c => c.values[0 := 0] }
      function UnsafeMapBase(c: Cell<int>): () ~> map<int, int> { () reads c => c.table[0 := 0] }
      function RefinedValue(c: Cell<int>): () ~> seq<int> { () reads c => [0][0 := c.refined] }
      function RefinedIndex(c: Cell<int>): () ~> seq<int> { () reads c => [0][c.refined := 0] }
      function RefinedKey(c: Cell<int>): () ~> map<int, int> { () reads c => map[0 := 0][c.refined := 0] }
      function RefinedCount(c: Cell<int>): () ~> multiset<int> { () reads c => multiset{0}[0 := c.refined] }
      function UnsafeGenericField<T>(c: Cell<T>, t: T): () ~> seq<T> { () reads c => [t][0 := c.generic] }
      function HeapCall(c: Cell<int>): () ~> seq<int> { () reads c => [0][0 := Read(c)] }
      function Higher(c: Cell<int>, f: int -> int): () ~> seq<int> { () reads c => [0][0 := f(c.x)] }
      twostate function Previous(c: Cell<int>): () ~> seq<int> { () reads c => [0][0 := old(c.x)] }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    foreach (var function in functions) {
      var expected = function.Name is "Sequence" or "Map" or "InfiniteMap" or "Multiset" or
        "Generic" or "Reference" or "Index" or "Range" or "Frame";
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
        // Structural values need no allocation premise. An original generic heap
        // field must remain excluded even when instantiated with a scalar type.
        Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
      }
    }
    Assert.Equal(19, functions.Count);
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task DatatypeChildrenRetainSourceChecks(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      datatype Pair = Pair(a: int, b: int)
      datatype Choice = Empty | Value(value: int)
      datatype Box<T> = Box(value: T)
      datatype Positive = Positive(value: nat)
      datatype Defaulted = Defaulted(value: int := 0)
      codatatype Stream = Cons(head: int, tail: Stream)
      class Cell<T> {
        var x: int
        var refined: nat
        var pair: Pair
        var generic: T
        constructor(v: T) { generic := v; }
      }
      function Read(c: Cell<int>): int reads c { c.x }
      function Constructor(c: Cell<int>): () ~> Pair { () reads c => Pair(c.x, 1) }
      function Tuple(c: Cell<int>): () ~> (int, int) { () reads c => (c.x, 1) }
      function Destructor(c: Cell<int>, p: Pair): () ~> int { () reads c => c.x + p.a }
      function Discriminator(c: Cell<int>, p: Choice): () ~> bool { () reads c => p.Value? && c.x > 0 }
      function PartialDestructor(c: Cell<int>, p: Choice): () ~> int {
        () requires p.Value? reads c => p.value + c.x
      }
      function ReferenceResult(c: Cell<int>): () ~> Box<Cell<int>> { () reads c => Box(c) }
      function Generic<T>(c: Cell<int>, t: T): () ~> Box<T> {
        () requires c.x > 0 reads c => Box(t)
      }
      function RefinedRhs(c: Cell<int>): () ~> Positive { () reads c => Positive(c.refined) }
      function UnsafeReceiver(c: Cell<int>): () ~> int { () reads c => c.pair.a }
      function UnsafeGenericField<T>(c: Cell<T>): () ~> Box<T> { () reads c => Box(c.generic) }
      function DefaultExplicit(c: Cell<int>): () ~> Defaulted { () reads c => Defaulted(c.x) }
      function DefaultOmitted(c: Cell<int>): () ~> Defaulted {
        () requires c.x > 0 reads c => Defaulted()
      }
      function CoConstructor(c: Cell<int>, tail: Stream): () ~> Stream { () reads c => Cons(c.x, tail) }
      function CoDestructor(c: Cell<int>, s: Stream): () ~> int { () reads c => s.head + c.x }
      function CoQuery(c: Cell<int>, s: Stream): () ~> bool { () reads c => s.Cons? && c.x > 0 }
      function HeapCall(c: Cell<int>): () ~> Box<int> { () reads c => Box(Read(c)) }
      function HigherOrder(c: Cell<int>, f: int -> int): () ~> Box<int> { () reads c => Box(f(c.x)) }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    foreach (var function in functions) {
      var expected = function.Name is "Constructor" or "Tuple" or "Destructor" or "Discriminator" or
        "PartialDestructor" or "ReferenceResult" or "Generic";
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        var instantiated = Assert.IsType<LambdaExpr>(substituter.Substitute(lambda));
        // A generic structural value needs no allocation assumption. An unchecked
        // generic heap field must remain excluded after instantiation, however.
        Assert.Equal(expected, BoogieGenerator.HasArbitraryHeapLambdaShape(instantiated));
      }
    }
    Assert.Equal(17, functions.Count);

    // Invariant-bearing datatypes retain their separate raw/finished-value checks.
    // Attach the same metadata that resolution uses, without enabling that option
    // or changing the expression types: eligibility must consult the declaration.
    var pair = program.DefaultModuleDef.TopLevelDecls.OfType<IndDatatypeDecl>()
      .Single(declaration => declaration.Name == "Pair");
    var choice = program.DefaultModuleDef.TopLevelDecls.OfType<IndDatatypeDecl>()
      .Single(declaration => declaration.Name == "Choice");
    pair.InvariantTypeDecl = new InvariantTypeDecl(pair);
    choice.InvariantTypeDecl = new InvariantTypeDecl(choice);
    foreach (var name in new[] { "Constructor", "Destructor", "Discriminator", "PartialDestructor" }) {
      var lambda = Assert.IsType<LambdaExpr>(functions.Single(function => function.Name == name).Body!.Resolved);
      Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
    }
  }

  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task ExactLetsRetainChildRestrictions(bool refresh) {
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> { var x: int
        var refined: nat
        var value: T
        constructor(v: T) { value := v; } }
      datatype Pair = Pair(a: int, b: int)
      function Reference(c: Cell<int>): int { 0 }
      function Body(c: Cell<int>): () ~> int { () reads c => (var n := c.x; n + 1) }
      function Range(c: Cell<int>): () ~> int { () requires (var n := c.x; n > 0) reads c => c.x }
      function Frame(c: Cell<int>): () ~> int { () reads (var cs := [c]; cs) => c.x }
      function Nested(c: Cell<int>): () ~> int { () reads c => (var n := c.x; var m := n + 1; m) }
      function Parallel(c: Cell<int>): () ~> int { () reads c => (var n, m := c.x, 1; n + m) }
      function Alias(c: Cell<int>): () ~> int { () reads c => (var d := c; d.x) }
      function Pattern(c: Cell<int>, p: Pair): () ~> int { () reads c => (var Pair(a, b) := p; c.x + a + b) }
      function RefinedRhs(c: Cell<int>): () ~> int { () reads c => (var n := c.refined; n) }
      function RefinedBody(c: Cell<int>): () ~> int { () reads c => (var n := c.x; n + c.refined) }
      ghost function SuchThat(c: Cell<int>): () ~> int { () reads c => (var n: int :| n == c.x; n) }
      function ReferenceCall(c: Cell<int>): () ~> int { () reads c => (var d := c; Reference(d)) }
      function GenericField<T>(c: Cell<T>): () ~> T { () reads c => (var n := c.value; n) }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(12, functions.Count);
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(function.Name is "Body" or "Range" or "Frame" or "Nested" or "Parallel" or "Alias" or "Pattern",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
          Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
      }
    }
    // Attributes are children too, even when they do not affect the let's value.
    var plain = Assert.IsType<LambdaExpr>(functions.Single(f => f.Name == "Body").Body!.Resolved);
    var binding = Assert.IsType<LetExpr>(plain.Body.Resolved);
    var refined = Assert.IsType<LambdaExpr>(functions.Single(f => f.Name == "RefinedRhs").Body!.Resolved);
    binding.Attributes = new Attributes("probe", [Assert.IsType<LetExpr>(refined.Body.Resolved).RHSs.Single()], null);
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(plain));
  }
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public async Task InfiniteAndFunctionFramesRetainChildRestrictions(bool refresh) {
    // Issue 703: iset frames and pure function-valued frames are selected; heap-reading
    // function frames, reference-bearing field frames and unsupported children are not.
    var (program, reporter) = await CardinalitySourceTests.ResolveAsync("""
      class Cell<T> { var x: int
        var n: nat
        var value: T
        constructor(v: T) { value := v; } }
      class Holder { var objects: iset<Holder> }
      function Identity<T>(t: T): T { t }
      function Captured(s: iset<Cell<int>>, c: Cell<int>): () ~> int { () requires c.x > 0 reads s => c.x }
      function Union(s: iset<Cell<int>>, t: iset<Cell<int>>): () ~> int { () reads s + t => 0 }
      function Display(c: Cell<int>): () ~> int { () reads iset{c} => c.x }
      function Pure(h: bool -> set<Cell<int>>, c: Cell<int>): () ~> int { () reads h, c => c.x }
      function PureSequence(h: int -> seq<Cell<int>>): () ~> int { () reads h => 0 }
      function Partial(h: int --> set<Cell<int>>): () ~> int { () reads h => 0 }
      function HeapReading(h: int ~> set<Cell<int>>): () ~> int { () reads h => 0 }
      function FieldFrame(c: Holder): () ~> int { () reads c.objects => 0 }
      function Refined(s: iset<Cell<int>>, c: Cell<int>): () ~> int { () reads s, c => c.n }
      function GenericField<T>(s: iset<Cell<T>>, c: Cell<T>): () ~> T { () reads s, c => c.value }
      function GenericCall<T>(h: bool -> set<Cell<T>>, t: T): () ~> T { () reads h => Identity(t) }
      """, refresh);
    Assert.True(reporter.ErrorCount == 0, string.Join(Environment.NewLine,
      reporter.AllMessages.Select(diagnostic => diagnostic.Message)));
    var functions = program.DefaultModuleDef.TopLevelDecls.OfType<DefaultClassDecl>()
      .SelectMany(declaration => declaration.Members).OfType<Function>()
      .Where(function => function.Body!.Resolved is LambdaExpr).ToList();
    Assert.Equal(11, functions.Count);
    foreach (var function in functions) {
      var lambda = Assert.IsType<LambdaExpr>(function.Body!.Resolved);
      Assert.Equal(function.Name is "Captured" or "Union" or "Display" or "Pure" or "PureSequence" or "Partial",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
          Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
      }
    }
    // Only the desugared frame comprehension is recognized: removing its "_reads" attribute
    // leaves an ordinary comprehension with a reference binder, which stays excluded.
    var pure = Assert.IsType<LambdaExpr>(functions.Single(f => f.Name == "PureSequence").Body!.Resolved);
    var frame = Assert.IsType<SetComprehension>(pure.Reads.Expressions.Single().E);
    var attributes = frame.Attributes;
    frame.Attributes = null;
    Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(pure));
    frame.Attributes = attributes;
    Assert.True(BoogieGenerator.HasArbitraryHeapLambdaShape(pure));
  }
}
