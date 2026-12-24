#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

namespace DafnyB3.Backend;

/// <summary>
/// Leaves out of an emitted procedure body what no path takes to a check (issue 793).
///
/// B3 explores each branch with the whole rest of the program as its continuation, and joins nothing, so code after
/// the obligation costs a number of paths exponential in the branches it holds, and none of them asks the solver
/// anything. The lowering emits a program per obligation, so most of a long procedure can follow its only check.
///
/// The body only moves forward: the lowering cuts every back edge, and an exit leaves a block that encloses it. One
/// backward pass therefore decides, for each point, whether a check can still be reached. Where none can, the path
/// ends: with <c>return</c> where a check follows the enclosing block, and otherwise with nothing, as nothing is left
/// to run into. Every path to a check keeps each of its statements, in order, so B3 sends the solver the same goals.
///
/// A path also ends where it enters an arm whose guard is a constant that excludes it, as Dafny's well-formedness checks
/// leave in numbers (<c>if (!true)</c>). What such a path assumes is contradictory, so its goals hold whatever they say.
/// These paths are kept only where no other path leads to a check: an obligation without goals is not proved.
/// </summary>
public static class B3DeadCode {
  private const string Return = "return";
  private const string Exit = "exit ";
  private const string Check = "check ";

  /// <summary>A block, read from its end. A statement list is cut back to where its output starts.</summary>
  private sealed class Block(int opener, string? label, bool after, int start) {
    public int Opener => opener;
    public string? Label => label;
    /// <summary>Whether a check can be reached from the end of the block.</summary>
    public bool After => after;
    /// <summary>The size of the output before the block's closing line.</summary>
    public int Start => start;
    /// <summary>Whether a check can be reached through an arm read so far.</summary>
    public bool AnyArm;
    /// <summary>The size of the output where the statement list being read starts.</summary>
    public int List;
  }

  /// <summary>
  /// The lines of <paramref name="body"/> that can matter to a check. Each line is one statement, or opens, divides or
  /// closes a block, as the emitter of <see cref="B3Lowering"/> writes them. <paramref name="infeasible"/> has the line
  /// that opens each arm no path can enter.
  /// </summary>
  public static List<string> Remove(IReadOnlyList<string> body, IReadOnlySet<int> infeasible) {
    var feasible = Pass(body, infeasible);
    // A nonempty result has a path to a check.
    return feasible.Count != 0 ? feasible : Pass(body, new HashSet<int>());
  }

  private static List<string> Pass(IReadOnlyList<string> body, IReadOnlySet<int> infeasible) {
    var openers = Openers(body);
    var output = new List<string>(); // from the last line to the first
    var blocks = new Stack<Block>();
    blocks.Push(new Block(-1, null, false, 0));
    var labels = new Dictionary<string, bool>();
    var live = false;

    // No check can be reached from here, so neither can what the list has after this point.
    void Dead(int line) {
      live = false;
      var block = blocks.Peek();
      output.RemoveRange(block.List, output.Count - block.List);
      if (block.After) { output.Add(Indentation(body[line]) + Return); }
    }

    for (var i = body.Count - 1; i >= 0; i--) {
      var line = body[i].Trim();
      if (line == "}") {
        var opener = body[openers[i]].Trim();
        var label = opener.EndsWith(": {") ? opener[..^": {".Length] : null;
        if (label != null) { labels.Add(label, live); }
        blocks.Push(new Block(openers[i], label, live, output.Count));
        output.Add(body[i]);
        blocks.Peek().List = output.Count;
      } else if (line is "} or {" or "} else {") {
        if (infeasible.Contains(i)) { Dead(i); }
        var block = blocks.Peek();
        block.AnyArm |= live;
        live = block.After;
        output.Add(body[i]);
        block.List = output.Count;
      } else if (line.EndsWith('{')) {
        if (infeasible.Contains(i)) { Dead(i); }
        var block = blocks.Pop();
        if (block.Opener != i) { throw new InvalidOperationException($"unbalanced B3 block: {line}"); }
        if (block.Label != null) { labels.Remove(block.Label); }
        live |= block.AnyArm;
        output.Add(body[i]);
        if (!live) {
          output.RemoveRange(block.Start, output.Count - block.Start);
          Dead(i);
        }
      } else if (line == Return) {
        Dead(i);
      } else if (line.StartsWith(Exit)) {
        if (labels[line[Exit.Length..]]) {
          live = true;
          var list = blocks.Peek().List;
          output.RemoveRange(list, output.Count - list);
          output.Add(body[i]);
        } else {
          Dead(i);
        }
      } else if (line.StartsWith(Check)) {
        live = true;
        output.Add(body[i]);
      } else if (live) {
        output.Add(body[i]);
      }
    }
    output.Reverse();
    return output;
  }

  /// <summary>For each closing line, the line that opens its block.</summary>
  private static Dictionary<int, int> Openers(IReadOnlyList<string> body) {
    var result = new Dictionary<int, int>();
    var open = new Stack<int>();
    for (var i = 0; i < body.Count; i++) {
      var line = body[i].Trim();
      if (line == "}") {
        result[i] = open.Pop();
      } else if (line.EndsWith('{') && !line.StartsWith('}')) {
        open.Push(i);
      }
    }
    if (open.Count != 0) { throw new InvalidOperationException("unclosed B3 block"); }
    return result;
  }

  private static string Indentation(string line) => new(' ', line.Length - line.TrimStart().Length);
}
