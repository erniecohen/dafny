#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;

namespace DafnyB3.Backend;

/// <summary>
/// How the pinned Boogie cuts each <c>while</c> of a structured implementation
/// (VCGeneration/Transformations/RemoveBackEdges.cs, <c>ConvertCfg2DagStandard</c>), computed on the structured
/// statements without building Boogie's blocks.
///
/// Boogie turns a <c>while</c> into a head block that holds the invariants and jumps to the body and to the exit
/// (Core/AST/StructuredBoogie/BigBlocksResolutionContext.cs); falling off the end of the body jumps back to the head.
/// Before it cuts, it prunes (Core/AST/Implementation.cs, <c>PruneUnreachableBlocks</c>, with its default
/// <c>/pruneInfeasibleEdges</c>): a block holding <c>assume false</c> or <c>assert false</c>, as a literal, reaches
/// no successor. The head is a loop head only if a back edge to it survives. Then, and only then, the head's
/// invariants are checked on entry, its back edges check them again and end in <c>assume false</c>, and the head
/// first havocs every variable assigned in the natural loop: the blocks from which a back edge can be reached without
/// passing the head. A block that only leaves the loop (by a <c>break</c>, a <c>return</c> or a literal
/// <c>assume false</c>) is not in the natural loop, so what it assigns is not havocked.
///
/// The analysis follows Boogie's graph exactly where the lowering supports the construct. Where it does not (a
/// <c>goto</c>, a labeled <c>break</c>), it assumes the back edge can be reached, which can only add havocs and
/// checks; the lowering rejects those constructs anyway.
/// </summary>
internal sealed class B3LoopCuts {
  /// <summary>
  /// A loop's cut: whether Boogie finds a back edge to its head, and the variables it then havocs at the head, in the
  /// order they are first assigned.
  /// </summary>
  internal sealed record Cut(bool HasBackEdge, IReadOnlyList<Variable> Targets);

  private readonly Dictionary<WhileCmd, Cut> cuts = new(ReferenceEqualityComparer.Instance);

  public B3LoopCuts(StmtList body) {
    Visit(body);
  }

  public Cut this[WhileCmd loop] => cuts[loop];

  private void Visit(StmtList list) {
    foreach (var block in list.BigBlocks) {
      switch (block.ec) {
        case IfCmd ifCmd:
          for (var branch = ifCmd; branch != null; branch = branch.ElseIf) {
            Visit(branch.Thn);
            if (branch.ElseBlock != null) { Visit(branch.ElseBlock); }
          }
          break;
        case WhileCmd loop:
          cuts[loop] = CutOf(loop);
          Visit(loop.Body);
          break;
      }
    }
  }

  private static Cut CutOf(WhileCmd loop) {
    // From the head, Boogie enters the body by assume guard; a literal false guard prunes the body.
    if (!BodyFeasible(loop)) { return new Cut(false, []); }
    // A back edge is falling off the end of the body. A break, out of this loop or any enclosing one, leaves it.
    if (!Reaches(loop.Body, true, false, null)) { return new Cut(false, []); }
    var targets = new List<Variable>();
    var seen = new HashSet<Variable>();
    Reaches(loop.Body, true, false, variable => {
      if (seen.Add(variable)) { targets.Add(variable); }
    });
    return new Cut(true, targets);
  }

  /// <summary>Boogie's body block starts with <c>assume guard</c>: pruned when the guard is the literal false.</summary>
  private static bool BodyFeasible(WhileCmd loop) => loop.Guard is not LiteralExpr { IsFalse: true };

  /// <summary>
  /// Boogie's exit block starts with <c>assume Expr.Not(guard)</c>, which is the literal false, and so pruned, exactly
  /// when the guard is Boogie's own <c>Expr.True</c> object (Dafny's loops use it). A guard that is merely equal to
  /// true leaves the exit block in the graph.
  /// </summary>
  internal static bool ExitPruned(Expr? guard) => ReferenceEquals(guard, Expr.True);

  /// <summary>Whether a block is pruned after its commands: it holds a literal false assumption or assertion.</summary>
  internal static bool HoldsLiteralFalse(BigBlock block) =>
    block.simpleCmds.Any(command => command is PredicateCmd { Expr: LiteralExpr { IsFalse: true } });

  /// <summary>
  /// Whether the back edge can be reached from the start of <paramref name="list"/>, when falling off its end reaches
  /// it exactly if <paramref name="fallOff"/>, and a break out of the innermost enclosing loop inside the analyzed
  /// loop reaches it exactly if <paramref name="breakOut"/> (false for the analyzed loop itself). With
  /// <paramref name="collect"/>, reports what each block reachable from the start of the list, and from which the
  /// back edge can be reached, assigns.
  /// </summary>
  private static bool Reaches(StmtList list, bool fallOff, bool breakOut, Action<Variable>? collect) {
    var blocks = list.BigBlocks;
    var reaches = new bool[blocks.Count + 1];
    reaches[blocks.Count] = fallOff;
    for (var i = blocks.Count - 1; i >= 0; i--) {
      reaches[i] = BlockReaches(blocks[i], reaches[i + 1], breakOut, null);
    }
    if (collect != null) {
      for (var i = 0; i < blocks.Count; i++) {
        if (reaches[i]) {
          foreach (var command in blocks[i].simpleCmds) {
            foreach (var variable in command.GetAssignedVariables()) { collect(variable); }
          }
          BlockReaches(blocks[i], reaches[i + 1], breakOut, collect);
        }
        // The blocks after one that cannot fall through are reachable only by a jump to their label.
        if (!FallsThrough(blocks[i])) { break; }
      }
    }
    return reaches[0];
  }

  private static bool BlockReaches(BigBlock block, bool after, bool breakOut, Action<Variable>? collect) {
    if (HoldsLiteralFalse(block)) { return false; }
    switch (block.tc) {
      case ReturnCmd:
        return false;
      case GotoCmd:
        return true; // not lowered; assume the worst
    }
    switch (block.ec) {
      case null:
        return after;
      case BreakCmd { Label: null }:
        return breakOut;
      case BreakCmd:
        return true; // a labeled break is not lowered; assume the worst
      case IfCmd ifCmd:
        return IfReaches(ifCmd, after, breakOut, collect);
      case WhileCmd inner: {
        // The inner head reaches the back edge through the inner exit, or through the inner body, whose own back
        // edge returns to the inner head and whose breaks go where the inner loop falls through to. Reachability is
        // the least fixpoint: first suppose the inner head does not reach it.
        var head = !ExitPruned(inner.Guard) && after;
        if (!head && BodyFeasible(inner)) { head = Reaches(inner.Body, false, after, null); }
        if (collect != null && BodyFeasible(inner)) { Reaches(inner.Body, head, after, collect); }
        return head;
      }
      default:
        return true; // not lowered; assume the worst
    }
  }

  /// <summary>As Boogie's if: the then branch starts with <c>assume guard</c>, the else branch with its negation.</summary>
  private static bool IfReaches(IfCmd ifCmd, bool after, bool breakOut, Action<Variable>? collect) {
    var thenFeasible = ifCmd.Guard is not LiteralExpr { IsFalse: true };
    var elseFeasible = !ExitPruned(ifCmd.Guard);
    var then = thenFeasible && Reaches(ifCmd.Thn, after, breakOut, collect);
    var otherwise = elseFeasible && (ifCmd.ElseIf != null ? IfReaches(ifCmd.ElseIf, after, breakOut, collect)
      : ifCmd.ElseBlock != null ? Reaches(ifCmd.ElseBlock, after, breakOut, collect)
      : after);
    return then || otherwise;
  }

  /// <summary>
  /// Whether control can continue past a block to the next one in its list, ignoring the back edge being analyzed.
  /// Used only to decide which blocks are reachable at all, so it may over-approximate.
  /// </summary>
  private static bool FallsThrough(BigBlock block) {
    if (HoldsLiteralFalse(block)) { return false; }
    if (block.tc is ReturnCmd) { return false; }
    if (block.tc is GotoCmd) { return true; }
    return block.ec is not BreakCmd;
  }
}
