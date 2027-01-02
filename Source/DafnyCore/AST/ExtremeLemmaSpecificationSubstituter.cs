#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The ExtremeLemmaSpecificationSubstituter copies a resolved precondition (or postcondition) of a least (resp.
/// greatest) lemma for the corresponding prefix lemma: it replaces the formals and the type parameters of the lemma by
/// those of the prefix lemma, and the calls and equalities in "friendlyCalls" by their prefix versions.
/// The result is resolved, too. Its types must not be inferred anew, because the proof of the prefix lemma is taken as
/// a proof of the extreme lemma, so the two specifications have to agree on them.
/// </summary>
class ExtremeLemmaSpecificationSubstituter : Substituter {
  private readonly bool isCoContext;
  private readonly ISet<Expression> friendlyCalls;
  private readonly Formal k;
  private readonly ErrorReporter reporter;
  private readonly SystemModuleManager systemModuleManager;

  private ExtremeLemmaSpecificationSubstituter(ISet<Expression> friendlyCalls, ExtremeLemma lemma, ErrorReporter reporter,
    SystemModuleManager systemModuleManager, bool isCoContext)
    : base(null,
      lemma.Ins.Zip(lemma.PrefixLemma.Ins.Skip(1)).ToDictionary(
        p => (IVariable)p.First, p => (Expression)new IdentifierExpr(p.Second.Origin, p.Second)),
      TypeParameter.SubstitutionMap(lemma.TypeArgs, lemma.PrefixLemma.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp)))) {
    this.isCoContext = isCoContext;
    this.friendlyCalls = friendlyCalls;
    this.reporter = reporter;
    this.systemModuleManager = systemModuleManager;
    k = lemma.PrefixLemma.K;
  }

  /// <summary>
  /// Return the copy of "expr", which must be a fresh, resolved expression: a substitution shares the parts that it does
  /// not change, and what later passes add to them, such as triggers, must not be added twice.
  /// </summary>
  public static Expression Copy(Expression expr, ISet<Expression> friendlyCalls, ExtremeLemma lemma, ErrorReporter reporter,
    SystemModuleManager systemModuleManager, bool isCoContext) {
    return new ExtremeLemmaSpecificationSubstituter(friendlyCalls, lemma, reporter, systemModuleManager, isCoContext).Substitute(expr);
  }

  public override Expression Substitute(Expression expr) {
    switch (expr) {
      case null:
        return null!; // the guard of "if *"
      case FunctionCallExpr e when friendlyCalls.Contains(e): {
          ReportPrefixVersion(e, e.Name);
          // the base class does not wrap the call
          var call = base.Substitute(e) as FunctionCallExpr ?? e;
          return Wrap(((ExtremePredicate)e.Function).CreatePrefixPredicateCall(call, CreateK()));
        }
      case FunctionCallExpr e:
        return Wrap(base.Substitute(e));
      case BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.EqCommon or BinaryExpr.ResolvedOpcode.NeqCommon } e
        when isCoContext && friendlyCalls.Contains(e): {
          var isEquality = e.ResolvedOp == BinaryExpr.ResolvedOpcode.EqCommon;
          var op = isEquality ? TernaryExpr.Opcode.PrefixEqOp : TernaryExpr.Opcode.PrefixNeqOp;
          ReportPrefixVersion(e, isEquality ? "==" : "!=");
          return new TernaryExpr(e.Origin, op, CreateK(), Substitute(e.E0), Substitute(e.E1)) { Type = Type.Bool };
        }
      case StaticReceiverExpr: {
          var receiver = (StaticReceiverExpr)base.Substitute(expr);
          // The type may use the name "C?", and we'd prefer it read "C"
          if (receiver.Type.Normalize() is UserDefinedType { ResolvedClass: ClassLikeDecl cl } type && type.Name != cl.Name) {
            receiver.Type = new UserDefinedType(type.Origin, cl.Name, cl, type.TypeArgs);
          }
          return receiver;
        }
      default:
        return base.Substitute(expr);
    }
  }

  /// <summary>
  /// The base class makes a let-such-that expression whose witness is that of the original, for use by the translator.
  /// The specification of the prefix lemma is still to be processed like any other, which takes an ordinary one.
  /// </summary>
  protected override Expression? SubstituteLet(LetExpr letExpr) {
    if (letExpr.Exact) {
      return base.SubstituteLet(letExpr);
    }
    var lhss = CreateCasePatternSubstitutions(letExpr.LHSs, true);
    var result = new LetExpr(letExpr.Origin, lhss, letExpr.RHSs.ConvertAll(Substitute), Substitute(letExpr.Body), false,
      SubstAttributes(letExpr.Attributes));
    foreach (var boundVar in letExpr.BoundVars) {
      substMap.Remove(boundVar);
    }
    return result;
  }

  private IdentifierExpr CreateK() => new(k.Origin, k);

  /// <summary>
  /// Give a resolved call the structure it would have been parsed to, which is what is printed.
  /// </summary>
  private Expression Wrap(Expression expr) {
    return expr is FunctionCallExpr call
      ? Expression.WrapResolvedCall(call, systemModuleManager)
      : expr;
  }

  private void ReportPrefixVersion(Expression expr, string name) {
    reporter.Info(MessageSource.Cloner, expr.Origin, $"{name}#[{k.Name}]");
  }
}
