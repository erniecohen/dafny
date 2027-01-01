using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny {
  public class FunctionCallSubstituter : Substituter {
    public readonly TraitDecl Tr;
    public readonly TopLevelDeclWithMembers Impl;

    // We replace all occurrences of the trait version of the function with the class version. This is only allowed if
    // the receiver is `this`. We underapproximate this by looking for a `ThisExpr`, which misses more complex
    // expressions that evaluate to one.
    public FunctionCallSubstituter(Dictionary<IVariable, Expression /*!*/> /*!*/ substMap, Dictionary<TypeParameter, Type> typeMap,
      TraitDecl parentTrait, TopLevelDeclWithMembers impl)
      : base(new ThisExpr(impl.Origin) { Type = UserDefinedType.FromTopLevelDecl(impl.Origin, impl) }, substMap, typeMap) {
      Tr = parentTrait;
      Impl = impl;
    }

    public override Expression Substitute(Expression expr) {
      if (expr is FunctionCallExpr e) {
        var receiver = SubstituteReceiver(e.Receiver);
        var newArgs = SubstituteExprList(e.Args);
        var typeApplicationAtEnclosingClass = e.TypeApplication_AtEnclosingClass;
        var function = e.Function;
        if ((e.Function.EnclosingClass == Tr || Tr.InheritedMembers.Contains(e.Function)) &&
            e.Receiver.Resolved is ThisExpr && receiver.Resolved is ThisExpr) {
          if (Impl.Members.Find(m => m.OverriddenMember == e.Function) is { } f) {
            receiver = new ThisExpr((TopLevelDeclWithMembers)f.EnclosingClass);
            function = (Function)f;
            typeApplicationAtEnclosingClass = receiver.Type.AsParentType(Impl).TypeArgs.ToList();
          } else if (Impl is NewtypeDecl newtype &&
                     newtype.InheritedOverrides.Find(entry => entry.Overriding.Overrides(e.Function)) is { } inherited) {
            // Impl inherits its version of the function from a base type
            function = (Function)inherited.Overriding;
            receiver = InheritedReceiver(newtype, function, receiver);
            typeApplicationAtEnclosingClass = receiver.Type.TypeArgs.ToList();
          }
        }
        return new FunctionCallExpr(e.Origin, e.NameNode, receiver, e.OpenParen, e.CloseParen, newArgs, e.AtLabel) {
          Function = function,
          Type = e.Type.Subst(typeMap),
          TypeApplication_AtEnclosingClass = SubstituteTypeList(typeApplicationAtEnclosingClass), // resolve here
          TypeApplication_JustFunction = SubstituteTypeList(e.TypeApplication_JustFunction), // resolve here
          IsByMethodCall = e.IsByMethodCall
        };
      }
      return base.Substitute(expr);
    }

    /// <summary>
    /// The receiver of "member", which "newtype" inherits from a base type, for the receiver "self" of type "newtype".
    /// </summary>
    public static Expression InheritedReceiver(NewtypeDecl newtype, MemberDecl member, Expression self) {
      var types = InheritedNewtypeOverride.ReceiverTypes(newtype, (TopLevelDeclWithMembers)member.EnclosingClass);
      return types!.Aggregate(self, (receiver, type) => new ConversionExpr(newtype.Origin, receiver, type) { Type = type });
    }
  }
}
