using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The labels of the statements that dominate the one being resolved. A break skips the labels declared after it, so
/// after a statement, only the labels that were in scope at the first break out of it stay in scope.
/// </summary>
public class DominatingLabels(DafnyOptions options) : Scope<Label>(options) {
  private readonly Dictionary<Statement, int> countBefore = new();
  private readonly Dictionary<Statement, HashSet<Label>> labelsAtFirstBreak = new();

  /// <summary>
  /// Whether to use the old, unsound rule: labels escape "forall" statement bodies, "by" blocks, assertions in
  /// expressions and blocks left by a "break", and an assertion's label is in scope in the assertion itself.
  /// </summary>
  public bool Legacy { get; } = options.Get(CommonOptionBag.LegacyLabelScope);

  public void Enter(Statement statement) {
    countBefore[statement] = Count;
    labelsAtFirstBreak.Remove(statement); // left behind if resolution of the statement was aborted and starts again
  }

  public void BreakOutOf(Statement target) {
    labelsAtFirstBreak.TryAdd(target, ThingsAfter(countBefore[target]).ToHashSet());
  }

  public void Leave(Statement statement) {
    countBefore.Remove(statement, out var count);
    if (labelsAtFirstBreak.Remove(statement, out var labels) && !Legacy) {
      RemoveAfter(count, label => !labels.Contains(label));
    }
  }

  /// <summary>
  /// Starts a part of the program that control does not leave to what follows it, such as the body of a "forall"
  /// statement, a "by" block or an expression. Its labels do not dominate what follows.
  /// </summary>
  public void PushProofMarker() {
    if (!Legacy) {
      PushMarker();
    }
  }

  public void PopProofMarker() {
    if (!Legacy) {
      PopMarker();
    }
  }
}
