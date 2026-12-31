// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using Microsoft.Boogie;
using Microsoft.Dafny;
using Bpl = Microsoft.Boogie;

namespace DafnyCore.Test.Verification;

/// <summary>
/// With --additional-axioms, a loop that cannot change the heap gets a free invariant that says so
/// (https://github.com/erniecohen/dafny/issues/1133). These tests look at the generated Boogie program, because the
/// resolver lets a function, a constant and a type clause assign the result of a lemma to a field, and Boogie rejects
/// what the verifier generates for that. The decision not to assume the invariant must not depend on that rejection.
/// </summary>
[Collection("Obligation translation")]
public class LoopHeapFrameTests {
  private const string Declarations =
    "class Cell { ghost var data: int } " +
    "lemma Nothing() {} " +
    "lemma One() returns (r: int) { r := 1; } ";

  private const string Harmless = "while i < 1 { Nothing(); i := i + 1; }";
  private const string Assigns = "while i < 1 { c.data := One(); i := i + 1; }";

  /// <summary>
  /// The number of loops for which the program assumes that they leave the heap unchanged.
  /// </summary>
  private static async Task<int> Frames(string source, bool additionalAxioms = true) {
    Microsoft.Dafny.Type.ResetScopes();
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    options.Set(CommonOptionBag.AdditionalAxioms, additionalAxioms);
    var reporter = new BatchErrorReporter(options);
    var result = await ProgramParser.Parse(Declarations + source, new Uri("untitled:loops.dfy"), reporter);
    await new ProgramResolver(result.Program).Resolve(CancellationToken.None);
    Assert.True(reporter.ErrorCount == 0, string.Join("\n", reporter.AllMessages.Select(message => message.Message)));
    var frames = 0;
    var loops = 0;
    foreach (var (_, program) in BoogieGenerator.Translate(result.Program, reporter)) {
      foreach (var loop in program.Implementations.SelectMany(implementation => Loops(implementation.StructuredStmts))) {
        loops++;
        frames += loop.Invariants.Count(IsFrame);
      }
    }
    Assert.NotEqual(0, loops);
    return frames;
  }

  private static IEnumerable<WhileCmd> Loops(StmtList? statements) {
    return statements == null ? [] : statements.BigBlocks.SelectMany(block => block.ec switch {
      WhileCmd loop => Loops(loop.Body).Prepend(loop),
      IfCmd choice => LoopsOfIf(choice),
      _ => []
    });
  }

  private static IEnumerable<WhileCmd> LoopsOfIf(IfCmd? choice) {
    return choice == null ? [] : Loops(choice.Thn).Concat(LoopsOfIf(choice.ElseIf)).Concat(Loops(choice.ElseBlock));
  }

  private static bool IsFrame(PredicateCmd invariant) {
    return invariant is AssumeCmd { Expr: NAryExpr { Fun: BinaryOperator { Op: BinaryOperator.Opcode.Eq } } equality } &&
           equality.Args[0] is Bpl.IdentifierExpr { Name: "$Heap" } &&
           equality.Args[1] is Bpl.IdentifierExpr before && before.Name.StartsWith("$LoopHeap$");
  }

  private static string In(string context, string loop) {
    var block = $"assert true by {{ var c: Cell :| assume {{:axiom}} true; var i := 0; {loop} }}";
    return context switch {
      "function" => $"function F(): int {{ {block} 0 }}",
      "twostate function" => $"twostate function F(): int {{ {block} 0 }}",
      "old" => $"twostate function F(): int {{ assert old({block} true); 0 }}",
      "precondition" => $"function F(): int requires {block} true {{ 0 }}",
      "constant" => $"const K: int := {block} 0",
      "subset type" => $"type T = x: int | ({block} 0 <= x)",
      "witness" => $"type T = x: int | 0 <= x witness ({block} 0)",
      "newtype" => $"newtype T = x: int | ({block} 0 <= x)",
      "default value" => $"datatype D = Mk(v: int := {block} 0)",
      _ => throw new ArgumentException(context)
    };
  }

  // The verifier cannot translate an assignment to a field inside "old".
  private static readonly string[] ContextNames = [
    "function", "twostate function", "precondition", "constant", "subset type", "witness", "newtype", "default value"
  ];

  public static IEnumerable<object[]> Contexts => ContextNames.Select(context => new object[] { context });

  [Theory]
  [MemberData(nameof(Contexts))]
  [InlineData("old")]
  public async Task LoopThatOnlyCallsLemmas(string context) {
    Assert.Equal(1, await Frames(In(context, Harmless)));
    Assert.Equal(0, await Frames(In(context, Harmless), additionalAxioms: false));
  }

  [Theory]
  [MemberData(nameof(Contexts))]
  public async Task LoopThatAssignsAField(string context) {
    Assert.Equal(0, await Frames(In(context, Assigns)));
  }

  [Theory]
  [MemberData(nameof(Contexts))]
  public async Task LoopWithoutBody(string context) {
    Assert.Equal(1, await Frames(In(context, "while i < 1 invariant c.data == c.data")));
    Assert.Equal(1, await Frames(In(context, "for j := 0 to 1 invariant c.data == c.data")));
    Assert.Equal(1, await Frames(In(context, "while (Nothing(); i < 1) invariant (Nothing(); c.data == c.data)")));
  }

  /// <summary>
  /// There, the translation of the omitted body does not assign $Heap.
  /// </summary>
  [Fact]
  public async Task LoopWithoutBodyInOld() {
    Assert.Equal(0, await Frames(In("old", "while i < 1 invariant c.data == c.data")));
    Assert.Equal(1, await Frames(In("old", "while (Nothing(); i < 1) invariant c.data == c.data")));
  }

  /// <summary>
  /// The omitted body cannot assign a field, but a statement in the rest of the loop can.
  /// </summary>
  [Theory]
  [InlineData("while (assert true by { c.data := One(); } i < 1) invariant c.data == c.data")]
  [InlineData("while i < 1 invariant assert true by { c.data := One(); } c.data == c.data")]
  [InlineData("while i < 1 invariant c.data == c.data decreases (assert true by { c.data := One(); } i)")]
  [InlineData("for j := 0 to (assert true by { c.data := One(); } 1) invariant c.data == c.data")]
  public async Task LoopWithoutBodyThatAssignsAField(string loop) {
    foreach (var context in ContextNames) {
      Assert.Equal(0, await Frames(In(context, loop)));
    }
  }

  [Fact]
  public async Task OnlyTheInnerLoopLeavesTheHeapUnchanged() {
    var nested = $"while i < 1 {{ c.data := One(); var j := i; i := 0; {Harmless} i := j + 1; }}";
    Assert.Equal(1, await Frames(In("function", nested)));
    Assert.Equal(1, await Frames($"ghost method M(c: Cell) modifies c {{ var i := 0; {nested} }}"));
  }

  /// <summary>
  /// The existing invariants of a loop in a method that modifies nothing say the same.
  /// </summary>
  [Fact]
  public async Task MethodThatModifiesNothing() {
    Assert.Equal(0, await Frames($"lemma L() {{ var i := 0; {Harmless} }}"));
    Assert.Equal(1, await Frames($"method M() {{ var i := 0; {Harmless} }}"));
    Assert.Equal(1, await Frames($"ghost method M(c: Cell) modifies c {{ var i := 0; {Harmless} }}"));
  }

  [Fact]
  public async Task Iterator() {
    Assert.Equal(0, await Frames($"iterator I(c: Cell) modifies c {{ var i := 0; {Harmless} }}"));
  }
}
