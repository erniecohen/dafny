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
      var expected = function.Name is "Length" or "Matrix" or "Cube" or "Generic" or "Formal" or "Nullable" or
        "UnguardedNull" or "Reference" or "Subset" or "Conditional" or "Sequence" or "Range" or "Frame";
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
      Assert.Equal(function.Name is "Plain" or "FiniteReads" or "SequenceReads" or "Binder", BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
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
      Assert.Equal(function.Name is "Sequence" or "Display" or "Slice" or "Conditional",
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
      Assert.Equal(function.Name is "Formal" or "Display" or "Sequence" or "Set",
        BoogieGenerator.HasArbitraryHeapLambdaShape(lambda));
      if (function.TypeArgs.Count != 0) {
        var substituter = new Substituter(null, new Dictionary<IVariable, Expression>(),
          new Dictionary<TypeParameter, DafnyType> { [function.TypeArgs.Single()] = DafnyType.Int });
        Assert.False(BoogieGenerator.HasArbitraryHeapLambdaShape(
          Assert.IsType<LambdaExpr>(substituter.Substitute(lambda))));
      }
    }
  }

}
