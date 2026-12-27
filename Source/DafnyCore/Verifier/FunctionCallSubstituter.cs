using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny {
  public class FunctionCallSubstituter : Substituter {
    public readonly TraitDecl Tr;
    public readonly TopLevelDeclWithMembers Impl;

    /// <summary>
    /// Whether "this" stays a value of the trait, converted from Impl, rather than becoming a value of type Impl.
    /// See https://github.com/erniecohen/dafny/issues/991: a trait value records which newtype it was converted from,
    /// so "this is N" in the trait's contract must be evaluated on that value, not on the representation of Impl,
    /// which Impl shares with its base type.  The receiver of a member selection or a function call needs no
    /// conversion here: the translation of the selection makes it.
    /// </summary>
    private readonly bool thisIsTraitValue;

    // We replace all occurrences of the trait version of the function with the class version. This is only allowed if
    // the receiver is `this`. We underapproximate this by looking for a `ThisExpr`, which misses more complex
    // expressions that evaluate to one.
    public FunctionCallSubstituter(Dictionary<IVariable, Expression /*!*/> /*!*/ substMap, Dictionary<TypeParameter, Type> typeMap,
      TraitDecl parentTrait, TopLevelDeclWithMembers impl, bool thisIsTraitValue)
      : base(new ThisExpr(impl.Origin) { Type = UserDefinedType.FromTopLevelDecl(impl.Origin, impl) }, substMap, typeMap) {
      Tr = parentTrait;
      Impl = impl;
      this.thisIsTraitValue = thisIsTraitValue;
    }

    /// <summary>
    /// The ThisExpr that is the receiver of the member selection being substituted, if any.
    /// </summary>
    private Expression selectedThis;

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
      if (expr is MemberSelectExpr select) {
        selectedThis = select.Obj.Resolved as ThisExpr;
        return base.Substitute(expr);
      }
      if (expr is ThisExpr && thisIsTraitValue) {
        if (expr == selectedThis) {
          selectedThis = null;
        } else if (((UserDefinedType)expr.Type.NormalizeExpand()).ResolvedClass is TraitDecl) {
          return new ConversionExpr(expr.Origin, base.Substitute(expr), expr.Type.Subst(typeMap)) { Type = expr.Type.Subst(typeMap) };
        }
      }
      return base.Substitute(expr);
    }

    /// <summary>
    /// Substitute in a component of a decreases clause.  As a component of its own, "this" is compared with the "this"
    /// of the implementation, and stands for the value of type Impl.  The conversion would only make the two
    /// incomparable: a value of a newtype is ordered as its base type, and a trait value by its rank.  It is not needed:
    /// a component of the one order never decreases to a component of the other, so replacing the trait value by the
    /// value it was made from, which happens in the call from the trait member to its implementation only, cannot
    /// be undone later, and there are no infinitely many such calls.
    /// </summary>
    public Expression SubstituteDecreases(Expression expr) {
      return SubstituteReceiver(expr);
    }

    private Expression SubstituteReceiver(Expression receiver) {
      return receiver.Resolved is ThisExpr thisExpr ? base.Substitute(thisExpr) : Substitute(receiver);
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
