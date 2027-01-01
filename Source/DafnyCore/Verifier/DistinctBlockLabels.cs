#nullable enable
using System.Collections.Generic;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

/// <summary>
/// Gives the labels in the body of an implementation different names.
///
/// Some statements are translated more than once in the same implementation: for example, the assertion of an
/// "assert E by { ... }" and a line of a calculation, which may both contain statement expressions, and the copies of
/// a precondition that {:autoReq} adds. A Dafny label has the same name in each of these translations, but Boogie does
/// not allow a label to be declared twice. The first declaration of a label keeps its name.
///
/// A jump goes to the end of a statement that contains it, or to the end of the body of a loop that contains it. So
/// among the declarations of its label, the target of a jump is the first one that follows the jump in the text.
/// </summary>
internal static class DistinctBlockLabels {
  public static void Establish(Bpl.StmtList body) {
    var blocks = InTextOrder(body).ToList();
    var names = new HashSet<string>();
    var hasDuplicate = false;
    foreach (var block in blocks) {
      if (block.LabelName != null && !names.Add(block.LabelName)) {
        hasDuplicate = true;
      }
    }
    if (!hasDuplicate) {
      return;
    }

    var declared = new HashSet<string>();
    var newNames = new Dictionary<Bpl.BigBlock, string>();
    foreach (var block in blocks.Where(block => block.LabelName != null)) {
      var name = block.LabelName;
      if (!declared.Add(name)) {
        // Labels that come from Dafny do not contain '#'.
        for (var i = 1; !names.Add(name); i++) {
          name = $"{block.LabelName}#{i}";
        }
      }
      newNames[block] = name;
    }

    // Going backward, the last declaration seen of a label is the first one that follows in the text.
    var nextDeclaration = new Dictionary<string, string>();
    for (var i = blocks.Count; 0 <= --i;) {
      var block = blocks[i];
      if (block.tc is Bpl.GotoCmd jump) {
        for (var j = 0; j < jump.LabelNames.Count; j++) {
          jump.LabelNames[j] = nextDeclaration.GetValueOrDefault(jump.LabelNames[j], jump.LabelNames[j]);
        }
      }
      if (newNames.TryGetValue(block, out var newName)) {
        nextDeclaration[block.LabelName] = newName;
        block.LabelName = newName;
      }
    }
  }

  /// <summary>
  /// The blocks of "statements", in the order in which their labels and their jumps occur in the text. A block has
  /// either nested blocks or a jump, and both come after its label.
  /// </summary>
  internal static IEnumerable<Bpl.BigBlock> InTextOrder(Bpl.StmtList? statements) {
    if (statements == null) {
      yield break;
    }
    foreach (var block in statements.BigBlocks) {
      yield return block;
      if (block.ec is Bpl.WhileCmd loop) {
        foreach (var nested in InTextOrder(loop.Body)) {
          yield return nested;
        }
      }
      for (var branch = block.ec as Bpl.IfCmd; branch != null; branch = branch.ElseIf) {
        foreach (var nested in InTextOrder(branch.Thn).Concat(InTextOrder(branch.ElseBlock))) {
          yield return nested;
        }
      }
    }
  }
}
