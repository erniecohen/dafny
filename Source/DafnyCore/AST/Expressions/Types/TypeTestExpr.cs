using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

public class TypeTestExpr : TypeUnaryExpr, ICloneable<TypeTestExpr> {
  /// <summary>
  /// Set under --legacy-unchecked-type-arguments. See ExpressionTester.IsTypeTestCompilable.
  /// </summary>
  [FilledInDuringResolution] public bool LegacyUncheckedTypeArguments;

  public TypeTestExpr(Cloner cloner, TypeTestExpr original) : base(cloner, original) {
    LegacyUncheckedTypeArguments = original.LegacyUncheckedTypeArguments;
  }

  [SyntaxConstructor]
  public TypeTestExpr(IOrigin origin, Expression e, Type toType)
    : base(origin, e, toType) {
    Contract.Requires(origin != null);
    Contract.Requires(e != null);
    Contract.Requires(toType != null);
  }

  public TypeTestExpr Clone(Cloner cloner) {
    return new TypeTestExpr(cloner, this);
  }
}