using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

public class Label {
  public IOrigin Tok;
  public string Name;
  string uniqueId = null;

  public string AssignUniqueId(FreshIdGenerator idGen) {
    if (ModuleNamingScope.Current is { } scope) {
      return scope.Name(this, () => idGen.FreshNumericId("label"));
    }
    if (uniqueId == null) {
      uniqueId = idGen.FreshNumericId("label");
    }
    return uniqueId;
  }

  /// <summary>
  /// The reason why "old@L", "unchanged@L", "fresh@L" and "F@L(...)" cannot use this label L, or null if they can.
  /// </summary>
  public virtual string/*?*/ WhyNoState => null;

  public Label(IOrigin tok, string/*?*/ name) {
    Contract.Requires(tok != null);
    Tok = tok;
    Name = name;
  }
}