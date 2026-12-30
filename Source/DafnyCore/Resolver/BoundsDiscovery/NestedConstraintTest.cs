#nullable enable
using System;
using System.Collections.Generic;

namespace Microsoft.Dafny;

/// <summary>
/// At run time, a set&lt;int&gt; and a set&lt;nat&gt; are the same kind of value, so the type of a value does not tell whether or not
/// it is a set&lt;nat&gt;. But the elements of the set can be tested. This class constructs such a test, as an ordinary resolved
/// expression, for the subset types that occur in the type arguments of finite collection types and tuple types.
///
/// The test exists only if the two types differ just by subset types whose constraints are compilable. In particular, there is no
/// test for the type arguments of classes, traits, arrow types, infinite collections, and datatypes other than tuples (which may
/// be recursive).
/// (See https://github.com/erniecohen/dafny/issues/931.)
/// </summary>
public static class NestedConstraintTest {
  /// <summary>
  /// Returns whether or not it can be tested at run time that a value of type "fromType" has type "toType".
  /// </summary>
  public static bool Exists(Type fromType, Type toType) {
    return Test(fromType, toType, null) != null;
  }

  /// <summary>
  /// Returns a test of the constraints in the type arguments of "toType", for a value "v" of type "fromType".
  /// The constraints of the subset type "toType" itself are not included. They may rely on the ones tested here, so the
  /// expression returned must be evaluated first.
  /// Returns "null" if there is nothing to test, or if there is no test (in which case the resolver has not accepted the bound).
  /// </summary>
  public static Expression? OfTypeArguments(IVariable v, Type fromType, Type toType) {
    if (fromType.IsSubtypeOf(toType, false, false)) {
      return null;
    }
    var test = Structure(fromType.NormalizeExpand(), toType.NormalizeExpand(), new IdentifierExpr(v.Origin, v));
    return test == null || LiteralExpr.IsTrue(test) ? null : test;
  }

  /// <summary>
  /// Returns an expression that says that "value", which has type "fromType", has type "toType", or "null" if there is none.
  /// If "value" is "null", then the result says only whether or not there is a test.
  /// </summary>
  private static Expression? Test(Type fromType, Type toType, Expression? value) {
    if (fromType.IsSubtypeOf(toType, false, false)) {
      return True;
    }
    if (toType.NormalizeExpandKeepConstraints() is UserDefinedType { ResolvedClass: SubsetTypeDecl decl } udt) {
      if (decl is NonNullTypeDecl || !((RedirectingTypeDecl)decl).ConstraintIsCompilable) {
        return null;
      }
      var baseTest = Test(fromType, decl.RhsWithArgument(udt.TypeArgs), value);
      if (baseTest == null || value == null) {
        return baseTest;
      }
      var substituter = new Substituter(null, new Dictionary<IVariable, Expression> { { decl.Var, value } },
        TypeParameter.SubstitutionMap(decl.TypeArgs, udt.TypeArgs));
      return Expression.CreateAnd(baseTest, substituter.Substitute(decl.Constraint));
    }
    return Structure(fromType.NormalizeExpand(), toType.NormalizeExpand(), value);
  }

  /// <summary>
  /// Like "Test", where neither type is a subset type.
  /// </summary>
  private static Expression? Structure(Type fromType, Type toType, Expression? value) {
    if (fromType.IsSubtypeOf(toType, false, false)) {
      return True;
    }
    switch (fromType, toType) {
      case (SetType { Finite: true } from, SetType { Finite: true } to):
        return ForAll(from.Arg, value,
          (e, elementType) => new SetBoundedPool(e, elementType, elementType, true), e => Test(from.Arg, to.Arg, e));
      case (MultiSetType from, MultiSetType to):
        return ForAll(from.Arg, value,
          (e, elementType) => new MultiSetBoundedPool(e, elementType, elementType), e => Test(from.Arg, to.Arg, e));
      case (SeqType from, SeqType to):
        return ForAll(from.Arg, value,
          (e, elementType) => new SeqBoundedPool(e, elementType, elementType), e => Test(from.Arg, to.Arg, e));
      case (MapType { Finite: true } from, MapType { Finite: true } to):
        return ForAll(from.Domain, value, (m, keyType) => new MapBoundedPool(m, keyType, keyType, true), key => {
          var keyTest = Test(from.Domain, to.Domain, key);
          var valueTest = Test(from.Range, to.Range, value == null ? null : Select(value, key!, from.Range));
          return keyTest == null || valueTest == null ? null : Expression.CreateAnd(keyTest, valueTest);
        });
      case (UserDefinedType { ResolvedClass: TupleTypeDecl tuple } from, UserDefinedType to) when to.ResolvedClass == tuple:
        Expression? result = True;
        for (var i = 0; i < tuple.Dims && result != null; i++) {
          if (from.TypeArgs[i].IsSubtypeOf(to.TypeArgs[i], false, false)) {
            continue;
          }
          if (tuple.ArgumentGhostness[i]) {
            return null;
          }
          var component = value == null ? null : Component(value, tuple, i, from.TypeArgs);
          var test = Test(from.TypeArgs[i], to.TypeArgs[i], component);
          result = test == null ? null : Expression.CreateAnd(result, test);
        }
        return result;
      default:
        return null;
    }
  }

  /// <summary>
  /// Returns "forall e: elementType :: e in collection ==> test(e)", where "bound" makes the bound for "e" from the collection.
  /// </summary>
  private static Expression? ForAll(Type elementType, Expression? collection, Func<Expression, Type, BoundedPool> bound,
    Func<Expression?, Expression?> test) {
    if (collection == null) {
      return test(null);
    }
    var element = new BoundVar(collection.Origin, "_element", elementType);
    var body = test(new IdentifierExpr(element.Origin, element));
    return body == null || LiteralExpr.IsTrue(body) ? body : new ForallExpr(collection.Origin, [element], null, body) {
      Bounds = [bound(collection, elementType)],
      Type = Type.Bool
    };
  }

  private static Expression Select(Expression map, Expression key, Type valueType) {
    return new SeqSelectExpr(map.Origin, true, map, key, null, new Token()) { Type = valueType };
  }

  private static Expression Component(Expression tuple, TupleTypeDecl decl, int index, List<Type> typeArguments) {
    return new MemberSelectExpr(tuple.Origin, tuple, decl.Ctors[0].Destructors[index]) {
      TypeApplicationAtEnclosingClass = typeArguments,
      Type = typeArguments[index]
    };
  }

  private static Expression True => Expression.CreateBoolLiteral(Token.NoToken, true);
}
