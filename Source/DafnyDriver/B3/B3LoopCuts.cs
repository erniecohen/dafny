#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using Microsoft.Boogie.GraphUtil;

namespace DafnyB3.Backend;

/// <summary>
/// How the pinned Boogie cuts the loops of a structured implementation
/// (VCGeneration/Transformations/RemoveBackEdges.cs, <c>ConvertCfg2DagStandard</c>), computed with Boogie's own
/// graph code on Boogie's own blocks.
///
/// When Boogie builds an implementation from structured statements, it also builds its blocks
/// (Core/AST/StructuredBoogie/BigBlocksResolutionContext.cs): a <c>while</c> becomes a head block that holds the
/// invariants and jumps to the body and to the exit; falling off the end of the body jumps back to the head; a
/// <c>break</c> jumps to the semantic successor of the loop; a <c>goto</c> jumps to the block of its label. Before it
/// cuts, Boogie prunes (Core/AST/Implementation.cs, <c>PruneUnreachableBlocks</c>, with its default
/// <c>/pruneInfeasibleEdges</c>): a block holding <c>assume false</c> or <c>assert false</c>, as a literal, reaches no
/// successor, and a block not reached from the entry is removed. On what remains (<c>Program.ProcessLoops</c>) it finds
/// the back edges, an edge whose target dominates its source, and each back edge's natural loop, the blocks from
/// which its source can be reached without passing its target (Graph/Graph.cs, <c>ComputeReducible</c>). The target
/// of a back edge is a loop head: its leading assertions are its invariants, checked on entry and at each back edge,
/// and it first havocs every variable assigned in its natural loops.
///
/// This class builds the same graph from the implementation's blocks, with the same pruning, and asks Boogie's
/// <see cref="Graph{Node}"/> for the heads, the back edges and the natural loops. It changes nothing in the blocks.
/// The lowering follows the structured statements, so the graph must agree with them: every head must be the head
/// block of a <c>while</c>. A back edge to any other block (which a <c>goto</c> to an earlier label makes, and a
/// <c>break</c> out of a loop whose semantic successor is an enclosing loop's statement) would make Boogie treat that
/// block's leading assertions as invariants, so such an implementation is unsupported, as is an irreducible one,
/// which Boogie would split first.
/// </summary>
internal sealed class B3LoopCuts {
  /// <summary>
  /// A loop's cut: whether Boogie finds a back edge to its head, and the variables it then havocs at the head, in the
  /// order of the blocks and commands that assign them.
  /// </summary>
  internal sealed record Cut(bool HasBackEdge, IReadOnlyList<Variable> Targets);

  private static readonly Cut NoCut = new(false, []);

  private readonly Dictionary<WhileCmd, Cut> cuts = new(ReferenceEqualityComparer.Instance);

  /// <summary>Why the graph does not fit the lowering, or null.</summary>
  public string? Unsupported { get; }

  public B3LoopCuts(Implementation implementation) {
    var blocks = implementation.Blocks;
    if (blocks == null || blocks.Count == 0) { return; }
    var byLabel = new Dictionary<string, Block>();
    foreach (var block in blocks) { byLabel.TryAdd(block.Label, block); }
    var heads = new Dictionary<Block, WhileCmd>();
    foreach (var (bigBlock, loop) in Loops(implementation.StructuredStmts)) {
      // The block of the while's own label holds the commands before the loop and jumps to the head alone.
      if (bigBlock.LabelName is not { } label || !byLabel.TryGetValue(label, out var before) ||
          before.TransferCmd is not GotoCmd { LabelNames.Count: 1 } toHead ||
          !byLabel.TryGetValue(toHead.LabelNames[0], out var head) ||
          !head.Cmds.SequenceEqual(loop.Yields.Cast<Cmd>().Concat(loop.Invariants))) {
        Unsupported = $"the blocks of the loop at line {loop.tok.line} do not match its structured statement";
        return;
      }
      heads[head] = loop;
    }
    var graph = Graph(blocks, byLabel);
    graph.ComputeLoops();
    if (!graph.Reducible) {
      Unsupported = "the implementation's control flow is irreducible";
      return;
    }
    var order = new Dictionary<Block, int>();
    for (var i = 0; i < blocks.Count; i++) { order[blocks[i]] = i; }
    foreach (var header in graph.Headers.OrderBy(header => order[header])) {
      if (!heads.TryGetValue(header, out var loop)) {
        Unsupported = $"a back edge jumps to the block {header.Label}, which is not the head of a loop";
        return;
      }
      // As VarsAssignedInLoop: what every block of every natural loop of the head assigns.
      var natural = new HashSet<Block>();
      foreach (var source in graph.BackEdgeNodes(header)) { natural.UnionWith(graph.NaturalLoops(header, source)); }
      var targets = new List<Variable>();
      var seen = new HashSet<Variable>();
      foreach (var block in natural.OrderBy(block => order[block])) {
        foreach (var command in block.Cmds) {
          foreach (var variable in command.GetAssignedVariables()) {
            if (seen.Add(variable)) { targets.Add(variable); }
          }
        }
      }
      cuts[loop] = new Cut(true, targets);
    }
  }

  /// <summary>The loop's cut; a loop Boogie finds no back edge to (or does not reach at all) is not cut.</summary>
  public Cut this[WhileCmd loop] => cuts.GetValueOrDefault(loop, NoCut);

  /// <summary>
  /// The graph <c>Program.ProcessLoops</c> analyzes: the blocks reached from the entry once
  /// <c>PruneUnreachableBlocks</c> has removed the successors of each block holding a literal false, and their edges.
  /// </summary>
  private static Graph<Block> Graph(IList<Block> blocks, Dictionary<string, Block> byLabel) {
    var graph = new Graph<Block>();
    graph.AddSource(blocks[0]);
    var reached = new HashSet<Block>();
    var pending = new Stack<Block>([blocks[0]]);
    while (pending.TryPop(out var block)) {
      if (!reached.Add(block) || block.TransferCmd is not GotoCmd jump || HoldsLiteralFalse(block.Cmds)) { continue; }
      foreach (var label in jump.LabelNames) {
        var target = byLabel[label];
        graph.AddEdge(block, target);
        pending.Push(target);
      }
    }
    return graph;
  }

  private static IEnumerable<(BigBlock, WhileCmd)> Loops(StmtList list) {
    foreach (var block in list.BigBlocks) {
      switch (block.ec) {
        case IfCmd ifCmd:
          for (var branch = ifCmd; branch != null; branch = branch.ElseIf) {
            foreach (var loop in Loops(branch.Thn)) { yield return loop; }
            if (branch.ElseBlock != null) {
              foreach (var loop in Loops(branch.ElseBlock)) { yield return loop; }
            }
          }
          break;
        case WhileCmd loop:
          yield return (block, loop);
          foreach (var inner in Loops(loop.Body)) { yield return inner; }
          break;
      }
    }
  }

  /// <summary>Whether a block is pruned after its commands: it holds a literal false assumption or assertion.</summary>
  internal static bool HoldsLiteralFalse(BigBlock block) => HoldsLiteralFalse(block.simpleCmds);

  private static bool HoldsLiteralFalse(IEnumerable<Cmd> commands) =>
    commands.Any(command => command is PredicateCmd { Expr: LiteralExpr { IsFalse: true } });
}
