using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {
  /// <summary>
  /// Whether the can-call assumption of "expr" holds for all values of its variables, and not only in the context for which
  /// "expr" is known to be well-formed. That is so if the functions that it calls have no preconditions, and if all arguments
  /// have the types of the parameters even where "expr" is not well-formed. This is an approximation that covers the usual
  /// frames and invariants, like "Repr()" and "forall n :: n in S ==> Reachable(root, n, S)".
  ///
  /// With "restricted", this is about the assumption under CanCallOptions.RestrictsCalls, in which WhereCallIsPossible adds
  /// the needed antecedent, including the precondition, to each call. The preconditions of the functions "enclosing" are
  /// being examined.
  /// </summary>
  private bool CanCallsHoldAnywhere(Expression expr, bool restricted = false, ImmutableHashSet<Function> enclosing = null) {
    enclosing ??= ImmutableHashSet<Function>.Empty;
    expr = expr.Resolved;
    switch (expr) {
      case LiteralExpr or ThisExpr or IdentifierExpr or StaticReceiverExpr:
        return true;
      case FunctionCallExpr { Function: SpecialFunction }:
        break;
      case FunctionCallExpr call:
        if (call.Function is TwoStateFunction) {
          return false;
        }
        if (call.Function.Req.Count != 0) {
          if (!restricted || enclosing.Contains(call.Function) ||
              !call.Function.Req.TrueForAll(req => CanCallsHoldAnywhere(req.E, true, enclosing.Add(call.Function)))) {
            return false;
          }
        }
        var typeArguments = call.GetTypeArgumentSubstitutions();
        if (restricted
            ? !call.Function.Ins.Zip(call.Args).All(p => HasSameValues(p.Second.Type, p.First.Type.Subst(typeArguments)))
            : !IsReceiver(call.Receiver) || !call.Function.Ins.Zip(call.Args).All(p => HasType(p.Second, p.First.Type.Subst(typeArguments)))) {
          return false;
        }
        break;
      case MemberSelectExpr { Member: ConstantField { Rhs: not null } }:
        return false;
      case MemberSelectExpr { Member: DatatypeDestructor } select:
        return HasItsType(select.Obj, restricted) && CanCallsHoldAnywhere(select.Obj, restricted, enclosing);
      case MemberSelectExpr { Member: Field }:
        break;
      case OldExpr:
        if (!restricted) {
          return false;
        }
        break;
      case BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.EqCommon or BinaryExpr.ResolvedOpcode.NeqCommon } equality:
        // the can-call assumption says that operands that are datatype values have one of the constructors
        if (MayBeDatatype(equality.E0.Type) && !(HasItsType(equality.E0, restricted) && HasItsType(equality.E1, restricted))) {
          return false;
        }
        break;
      case LetExpr { Exact: true } let:
        if (!let.LHSs.Zip(let.RHSs).All(p => p.First.Var != null && HasType(p.Second, p.First.Var.Type, restricted))) {
          return false;
        }
        break;
      case QuantifierExpr quantifier:
        return (quantifier.Range == null || CanCallsHoldAnywhere(quantifier.Range, restricted, enclosing)) &&
               CanCallsHoldAnywhere(quantifier.Term, restricted, enclosing);
      case UnaryExpr or BinaryExpr or ITEExpr or DisplayExpression or SeqSelectExpr or MultiSelectExpr or DatatypeValue:
        break;
      default:
        return false;
    }
    return expr.SubExpressions.All(e => CanCallsHoldAnywhere(e, restricted, enclosing));

    bool MayBeDatatype(Type type) => type.NormalizeToAncestorType().AsDatatype != null || type.IsTypeParameter || type.IsAbstractType;
    bool HasSameValues(Type a, Type b) => a.Equals(b) || (a.IsRefType && b.IsRefType);
  }

  /// <summary>
  /// "fact" under the condition that the function can be called with the arguments of the call: they have the types of the
  /// parameters, and the precondition holds. The precondition is well-formed for all arguments that have these types. The
  /// calls in it are in turn assumed to be allowed where they are.
  /// </summary>
  private Bpl.Expr WhereCallIsPossible(FunctionCallExpr call, ExpressionTranslator etran, CanCallOptions options, Bpl.Expr fact) {
    var condition = ArgumentsArePossible(call, etran, options.InOldState);
    Bpl.Expr result = Bpl.Expr.True;
    if (call.Function.Req.Count != 0) {
      // The assumption about the calls in the receiver and the arguments is made separately
      Expression Translated(Expression e) => e.Resolved is LiteralExpr or IdentifierExpr or ThisExpr or StaticReceiverExpr
        ? e : new BoogieWrapper(etran.TrExpr(e), e.Type);
      var substMap = new Dictionary<IVariable, Expression>();
      foreach (var (formal, arg) in call.Function.Ins.Zip(call.Args)) {
        substMap.Add(formal, Translated(arg));
      }
      foreach (var req in call.Function.Req) {
        var precondition = Substitute(req.E, Translated(call.Receiver), substMap, call.GetTypeArgumentSubstitutions());
        result = BplAnd(result, BplImp(condition, etran.CanCallAssumption(precondition, options)));
        condition = BplAnd(condition, etran.TrExpr(precondition));
      }
    }
    return BplAnd(result, BplImp(condition, fact));
  }

  /// <summary>
  /// The arguments of the call have the types of the parameters, unless that is known anyway and, if "inOldState", they are
  /// allocated in the state of "etran".
  /// </summary>
  private Bpl.Expr ArgumentsArePossible(FunctionCallExpr call, ExpressionTranslator etran, bool inOldState) {
    Bpl.Expr result = Bpl.Expr.True;
    if (!call.Function.IsStatic) {
      var receiver = etran.TrExpr(call.Receiver);
      if (!IsReceiver(call.Receiver, inOldState)) {
        result = MkIs(receiver, call.Receiver.Type);
        if (call.Receiver.Type.IsRefType) {
          result = BplAnd(ReceiverNotNull(receiver), result);
        }
      }
      result = BplAnd(result, IsAllocated(call.Receiver, call.Receiver.Type));
    }
    var typeArguments = call.GetTypeArgumentSubstitutions();
    foreach (var (formal, arg) in call.Function.Ins.Zip(call.Args)) {
      var type = formal.Type.Subst(typeArguments);
      if (!HasType(arg, type, inOldState)) {
        result = BplAnd(result, GetWhereClause(call.Origin, etran.TrExpr(arg), type, etran, NOALLOC) ?? Bpl.Expr.True);
      }
      result = BplAnd(result, IsAllocated(arg, type));
    }
    return result;

    Bpl.Expr IsAllocated(Expression expr, Type type) =>
      inOldState && type.MayInvolveReferences ? MkIsAlloc(etran.TrExpr(expr), type, etran.HeapExpr) : Bpl.Expr.True;
  }

  private bool IsReceiver(Expression receiver, bool inOldState = false) {
    return receiver.Resolved is ThisExpr or StaticReceiverExpr ||
      (HasItsType(receiver, inOldState) && (!receiver.Type.IsRefType || receiver.Type.IsNonNullRefType));
  }

  private bool HasType(Expression expr, Type type, bool inOldState = false) {
    return expr.Type.Equals(type, true) && HasItsType(expr, inOldState);
  }

  /// <summary>
  /// Whether the value of "expr" has the type of "expr", with its constraints, even where "expr" is not well-formed.
  /// </summary>
  private bool HasItsType(Expression expr, bool inOldState = false) {
    if (expr.Type.NormalizeExpandKeepConstraints() is BoolType or IntType or RealType) {
      return true;
    }
    return expr.Resolved switch {
      LiteralExpr or ThisExpr => true,
      IdentifierExpr identifier => !DefiniteAssignmentTrackers.ContainsKey(identifier.Var.UniqueName ?? ""),
      // In the first part of a constructor, the fields of "this" are variables that may be unassigned
      MemberSelectExpr { Member: Field and not DatatypeDestructor } select =>
        IsReceiver(select.Obj, inOldState) && !(inBodyInitContext && Expression.AsThis(select.Obj) != null),
      // The arguments need not be allocated in an old state
      FunctionCallExpr { Function: not SpecialFunction } call => !inOldState && CanCallsHoldAnywhere(call),
      OldExpr old => HasItsType(old.Expr, true),
      SetDisplayExpr display => display.Type.NormalizeExpand() is SetType setType &&
        display.Elements.TrueForAll(e => HasType(e, setType.Arg, inOldState)),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Union } union =>
        HasType(union.E0, union.Type, inOldState) && HasType(union.E1, union.Type, inOldState),
      _ => false
    };
  }
}
