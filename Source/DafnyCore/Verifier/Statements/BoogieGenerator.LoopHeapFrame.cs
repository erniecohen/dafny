#nullable enable
using System.Collections.Generic;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {
  /// <summary>
  /// Assume, as a free invariant of a loop that cannot change the heap, that $Heap is what it was just before the loop.
  /// Boogie havocs $Heap at the head of a loop that assigns it, and a call of a lemma does so. This must be called when
  /// nothing but the loop itself remains to be added to "builder". See docs/dev/additional-axioms.md.
  /// </summary>
  private void AddLoopHeapFrame(LoopStmt loop, List<Bpl.PredicateCmd> invariants, Bpl.StmtList body,
    BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran, string suffix) {
    if (!options.Get(CommonOptionBag.AdditionalAxioms) || !AssignsHeap(body) || !LeavesHeapUnchanged(loop, etran)) {
      return;
    }
    // This is $Heap also inside an "old" expression, where "etran" names another heap (see BuildWithHeapAs).
    var heap = new ExpressionTranslator(this, Predef, loop.Origin, null).HeapCastToIdentifierExpr;
    if (codeContext is IMethodCodeContext { AllowsAllocation: false, Modifies.Expressions.Count: 0 } &&
        etran.HeapExpr is Bpl.IdentifierExpr current && current.Name == heap.Name) {
      return; // the boilerplate invariants say so already
    }
    var name = "$LoopHeap$" + suffix;
    var heapBeforeLoop = new Bpl.IdentifierExpr(loop.Origin, locals.GetOrCreate(name,
      () => new Bpl.LocalVariable(loop.Origin, new Bpl.TypedIdent(loop.Origin, name, Predef.HeapType))));
    builder.Add(Bpl.Cmd.SimpleAssign(loop.Origin, heapBeforeLoop, heap));
    invariants.Add(TrAssumeCmd(loop.Origin, Bpl.Expr.Eq(heap, heapBeforeLoop)));
  }

  /// <summary>
  /// Does Boogie havoc $Heap at the head of a loop with this body? Every procedure for a Dafny declaration modifies $Heap.
  /// </summary>
  private bool AssignsHeap(Bpl.StmtList statements) {
    return DistinctBlockLabels.InTextOrder(statements).SelectMany(block => block.simpleCmds).Any(cmd => cmd switch {
      Bpl.CallCmd => true,
      Bpl.HavocCmd havoc => havoc.Vars.Any(v => v.Name == Predef.HeapVarName),
      Bpl.AssignCmd assign => assign.Lhss.Any(lhs => lhs.DeepAssignedIdentifier.Name == Predef.HeapVarName),
      _ => false
    });
  }

  /// <summary>
  /// Is the heap at every arrival at the head of the loop, inside the context being translated, the heap before the loop?
  /// This looks at the statements themselves and does not rely on what the resolver allows in the context. For example,
  /// the resolver lets a function assign the result of a lemma to a field.
  /// </summary>
  private bool LeavesHeapUnchanged(LoopStmt loop, ExpressionTranslator etran) {
    if (codeContext is null or IteratorDecl) {
      return false;
    }
    // Only methods have modifies clauses. "etran" has another modifies frame inside a statement with one of its own.
    var visitor = new HeapChangeVisitor(codeContext is not IMethodCodeContext &&
      etran.modifiesFrame == new ExpressionTranslator(this, Predef, loop.Origin, null).modifiesFrame);
    visitor.Visit(loop, null);
    return !visitor.MayChangeHeap;
  }

  /// <summary>
  /// Looks for anything in a statement that may change the heap. It knows which statements do not; any other kind of
  /// statement counts as one that may.
  /// If "emptyFrame", nothing around the statement lets the omitted body of a loop change the heap, so only a modifies
  /// clause of a loop can.
  /// </summary>
  private class HeapChangeVisitor(bool emptyFrame) : TopDownVisitor<object?> {
    public bool MayChangeHeap { get; private set; }

    protected override bool VisitOneExpr(Expression expr, ref object? st) {
      return !MayChangeHeap;
    }

    protected override bool VisitOneStmt(Statement stmt, ref object? st) {
      MayChangeHeap = MayChangeHeap || !LeavesHeapUnchangedItself(stmt);
      return !MayChangeHeap;
    }

    /// <summary>
    /// Apart from its substatements, does "stmt" leave the heap unchanged?
    /// </summary>
    private bool LeavesHeapUnchangedItself(Statement stmt) {
      return stmt switch {
        SingleAssignStmt assign => IsLocal(assign.Lhs) && assign.Rhs is ExprRhs or HavocRhs,
        AssignSuchThatStmt assign => assign.Lhss.All(IsLocal),
        // A lemma does not even allocate. Its results may still be stored in the heap.
        CallStmt call => call.Method.IsLemmaLike && call.Lhs.All(IsLocal),
        // A loop without a body may do whatever its frame allows, and so may, for its context, an opaque block.
        LoopStmt { Mod.Expressions.Count: > 0 } when emptyFrame => false,
        OneBodyLoopStmt { Body: null } => emptyFrame,
        LoopStmt => true,
        OpaqueBlock => false,
        AssignStatement assign => assign.ResolvedStatements != null,
        ReturnStmt { Rhss: null } => true,
        ReturnStmt ret => ret.HiddenUpdate?.ResolvedStatements?.All(LeavesHeapUnchangedItself) == true,
        // These change the heap only by a statement in them, for example the assignment of a "forall" statement.
        AssignOrReturnStmt or VarDeclStmt or VarDeclPattern or BlockStmt or IfStmt or ForallStmt or
          AlternativeStmt or NestedMatchStmt or MatchStmt or PredicateStmt or CalcStmt or BlockByProofStmt or
          HideRevealStmt or BreakOrContinueStmt or PrintStmt => true,
        _ => false
      };
    }

    private static bool IsLocal(Expression lhs) {
      return lhs.Resolved is IdentifierExpr;
    }
  }
}
