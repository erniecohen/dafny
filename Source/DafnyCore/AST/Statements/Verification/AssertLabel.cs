using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

public class AssertLabel : Label {

  [FilledInDuringTranslation] private Boogie.Expr expression;

  public Boogie.Expr E {
    get => ModuleNamingScope.Current is { } scope
      ? scope.FindValue<Boogie.Expr>(this, "assert-label") : expression;
    set {
      if (ModuleNamingScope.Current is { } scope) {
        scope.SetValue(this, "assert-label", value);
      } else {
        expression = value;
      }
    }
  }

  /// <summary>
  /// Whether this is the label of a precondition. No heap is recorded for such a label, unlike for the label of a statement.
  /// </summary>
  public bool IsPrecondition { get; set; }

  public override string/*?*/ WhyNoState => IsPrecondition
    ? $"label '{Name}' is on a precondition, so it does not denote a state; omit '@{Name}' to use the state that 'old' denotes"
    : null;

  public AssertLabel(IOrigin tok, string name)
    : base(tok, name) {
    Contract.Requires(tok != null);
    Contract.Requires(name != null);
  }
}
