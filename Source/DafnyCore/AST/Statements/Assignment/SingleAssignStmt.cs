using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

public class SingleAssignStmt : Statement, ICloneable<SingleAssignStmt> {
  public Expression Lhs;
  public AssignmentRhs Rhs;
  public override IEnumerable<INode> Children => new List<Node> { Lhs, Rhs }.Where(x => x != null);
  public override IEnumerable<INode> PreResolveChildren => Children;

  public override IEnumerable<IdentifierExpr> GetAssignedLocals() {
    return new[] { Lhs.Resolved }.OfType<IdentifierExpr>();
  }

  [ContractInvariantMethod]
  void ObjectInvariant() {
    Contract.Invariant(Lhs != null);
    Contract.Invariant(Rhs != null);
  }

  public SingleAssignStmt Clone(Cloner cloner) {
    return new SingleAssignStmt(cloner, this);
  }

  public SingleAssignStmt(Cloner cloner, SingleAssignStmt original) : base(cloner, original) {
    Lhs = cloner.CloneExpr(original.Lhs);
    Rhs = cloner.CloneRHS(original.Rhs);
  }

  public SingleAssignStmt(IOrigin origin, Expression lhs, AssignmentRhs rhs)
    : base(origin) {
    Contract.Requires(origin != null);
    Contract.Requires(lhs != null);
    Contract.Requires(rhs != null);
    Lhs = lhs;
    Rhs = rhs;
  }

  public override IEnumerable<Statement> SubStatements {
    get {
      foreach (var s in Rhs.SubStatements) {
        yield return s;
      }
    }
  }

  public override IEnumerable<Statement> PreResolveSubStatements {
    get {
      foreach (var s in Rhs.PreResolveSubStatements) {
        yield return s;
      }
    }
  }

  public override IEnumerable<Expression> NonSpecificationSubExpressions {
    get {
      foreach (var e in base.NonSpecificationSubExpressions) { yield return e; }
      yield return Lhs;
      foreach (var ee in Rhs.NonSpecificationSubExpressions) {
        yield return ee;
      }
    }
  }

  public override IEnumerable<Expression> SpecificationSubExpressions {
    get {
      foreach (var e in base.SpecificationSubExpressions) { yield return e; }
      foreach (var ee in Rhs.SpecificationSubExpressions) {
        yield return ee;
      }
    }
  }

  /// <summary>
  /// This method assumes "lhs" has been successfully resolved.
  /// </summary>
  public static bool LhsIsToGhost(Expression lhs) {
    Contract.Requires(lhs != null);
    return LhsIsToGhost_Which(lhs) == NonGhostKind.IsGhost;
  }
  public static bool LhsIsToGhostOrAutoGhost(Expression lhs) {
    Contract.Requires(lhs != null);
    return LhsIsToGhost_Which(lhs) == NonGhostKind.IsGhost || lhs.Resolved is AutoGhostIdentifierExpr;
  }
  public enum NonGhostKind { IsGhost, Variable, Field, ArrayElement }
  public static string NonGhostKind_To_String(NonGhostKind gk) {
    Contract.Requires(gk != NonGhostKind.IsGhost);
    switch (gk) {
      case NonGhostKind.Variable: return "non-ghost variable";
      case NonGhostKind.Field: return "non-ghost field";
      case NonGhostKind.ArrayElement: return "array element";
      default:
        Contract.Assume(false);  // unexpected NonGhostKind
        throw new Cce.UnreachableException();  // please compiler
    }
  }
  /// <summary>
  /// This method assumes "lhs" has been successfully resolved.
  /// </summary>
  public static NonGhostKind LhsIsToGhost_Which(Expression lhs) {
    Contract.Requires(lhs != null);
    lhs = lhs.Resolved;
    if (lhs is AutoGhostIdentifierExpr) {
      // TODO: Should we return something different for this case?
      var x = (IdentifierExpr)lhs;
      if (!x.Var.IsGhost) {
        return NonGhostKind.Variable;
      }
    } else if (lhs is IdentifierExpr) {
      var x = (IdentifierExpr)lhs;
      if (!x.Var.IsGhost) {
        return NonGhostKind.Variable;
      }
    } else if (lhs is MemberSelectExpr) {
      var x = (MemberSelectExpr)lhs;
      if (!x.Member.IsGhost) {
        return NonGhostKind.Field;
      }
    } else {
      // LHS denotes an array element, which is always non-ghost
      return NonGhostKind.ArrayElement;
    }
    return NonGhostKind.IsGhost;
  }

  /// <summary>
  /// Whether "lhs" denotes compiled state, which a statement in a ghost context must not assign, since it is erased.
  /// The variables of a ghost member are never compiled, even if they aren't marked as ghost.
  /// </summary>
  public static bool IsCompiledStateInGhostContext(Expression lhs, ICodeContext codeContext, bool inConstructorInitializationPhase) {
    var gk = LhsIsToGhost_Which(lhs);
    if (gk == NonGhostKind.IsGhost || (gk == NonGhostKind.Variable && codeContext.IsGhost)) {
      return false;
    }
    // In the first division (before "new;") of a ghost constructor, allow assignment to non-ghost field of the object being constructed
    return !(inConstructorInitializationPhase && codeContext is Constructor && codeContext.IsGhost &&
             lhs.Resolved is MemberSelectExpr mse && mse.Obj.Resolved is ThisExpr);
  }

  public static string AssignmentForbiddenInGhostContext(Expression lhs, ICodeContext codeContext) {
    string reason;
    if (codeContext.IsGhost) {
      reason = string.Format("this is a ghost {0}", codeContext is MemberDecl member ? member.WhatKind : "context");
    } else {
      reason = "the statement is in a ghost context; e.g., it may be guarded by a specification-only expression";
    }
    return $"assignment to {NonGhostKind_To_String(LhsIsToGhost_Which(lhs))} is not allowed in this context, because {reason}";
  }

  /// <summary>
  /// Reports each of "lhss" that denotes a field or an array element, if the assignment to it is in a proof. The goal of
  /// a proof is checked in the state in which the proof ends, but is then assumed in the state before the proof, so a
  /// proof that updated the heap could prove anything (https://github.com/erniecohen/dafny/issues/1160). The hidden
  /// --legacy-unchecked-ghost-targets reports only a proof outside of a method or iterator, where no modifies clause
  /// exists that the assignment could be checked against (https://github.com/erniecohen/dafny/issues/1154).
  /// </summary>
  public static void CheckNoHeapUpdateInProof(ErrorReporter reporter, IEnumerable<Expression> lhss,
    ICodeContext codeContext, string proofContext) {
    if (proofContext == null || (reporter.Options.Get(CommonOptionBag.LegacyUncheckedGhostTargets) &&
                                 CodeContextWrapper.Unwrap(codeContext) is IMethodCodeContext)) {
      return;
    }
    foreach (var lhs in lhss.Select(lhs => lhs.Resolved).Where(lhs => lhs is not IdentifierExpr)) {
      reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_no_heap_update_in_proof, lhs.Origin,
        $"{proofContext} is not allowed to make heap updates");
    }
  }

  public override void ResolveGhostness(ModuleResolver resolver, ErrorReporter reporter, bool mustBeErasable,
    ICodeContext codeContext,
    string proofContext,
    bool allowAssumptionVariables, bool inConstructorInitializationPhase) {
    var lhs = Lhs.Resolved;

    // Make an auto-ghost variable a ghost if the RHS is a ghost
    if (lhs.Resolved is AutoGhostIdentifierExpr autoGhostIdExpr) {
      if (Rhs is ExprRhs eRhs && ExpressionTester.UsesSpecFeatures(eRhs.Expr)) {
        autoGhostIdExpr.Var.MakeGhost();
      } else if (Rhs is AllocateClass allocateClass) {
        if (allocateClass.InitCall != null && allocateClass.InitCall.Method.IsGhost) {
          autoGhostIdExpr.Var.MakeGhost();
        }
      } else if (Rhs is AllocateArray allocateArray) {
        if (allocateArray.ArrayDimensions.Exists(ExpressionTester.UsesSpecFeatures)) {
          autoGhostIdExpr.Var.MakeGhost();
        } else if (allocateArray.ElementInit != null && ExpressionTester.UsesSpecFeatures(allocateArray.ElementInit)) {
          autoGhostIdExpr.Var.MakeGhost();
        } else if (allocateArray.InitDisplay != null && allocateArray.InitDisplay.Any(ExpressionTester.UsesSpecFeatures)) {
          autoGhostIdExpr.Var.MakeGhost();
        }
      }
    }

    if (proofContext != null && Rhs is TypeRhs) {
      reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_new_forbidden_in_proof, Rhs.Origin, $"{proofContext} is not allowed to use 'new'");
    }

    var gk = LhsIsToGhost_Which(lhs);
    if (gk == NonGhostKind.IsGhost) {
      IsGhost = true;
      if (proofContext != null && !(lhs is IdentifierExpr)) {
        reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_no_heap_update_in_proof, lhs.Origin, $"{proofContext} is not allowed to make heap updates");
      }
      if (Rhs is AllocateClass { InitCall: not null } tRhs) {
        tRhs.InitCall.ResolveGhostness(resolver, reporter, true, codeContext, proofContext, allowAssumptionVariables, inConstructorInitializationPhase);
      }
    } else if (gk == NonGhostKind.Variable && codeContext.IsGhost) {
      // cool, but the constructor must be ghost here, too
      if (mustBeErasable && Rhs is AllocateClass { InitCall: not null } tRhs &&
          !reporter.Options.Get(CommonOptionBag.LegacyUncheckedGhostTargets)) {
        tRhs.InitCall.ResolveGhostness(resolver, reporter, true, codeContext, proofContext, allowAssumptionVariables, inConstructorInitializationPhase);
      }
    } else if (mustBeErasable) {
      if (IsCompiledStateInGhostContext(lhs, codeContext, inConstructorInitializationPhase)) {
        reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_assignment_forbidden_in_context, this,
          AssignmentForbiddenInGhostContext(lhs, codeContext));
      }
    } else {
      if (gk == NonGhostKind.Field) {
        var mse = (MemberSelectExpr)lhs;
        ExpressionTester.CheckIsCompilable(resolver, reporter, mse.Obj, codeContext);
      } else if (gk == NonGhostKind.ArrayElement) {
        ExpressionTester.CheckIsCompilable(resolver, reporter, lhs, codeContext);
      }

      if (Rhs is ExprRhs) {
        var rhs = (ExprRhs)Rhs;
        if (!LhsIsToGhost(lhs)) {
          ExpressionTester.CheckIsCompilable(resolver, reporter, rhs.Expr, codeContext);
        }
      } else if (Rhs is HavocRhs) {
        // cool
      } else if (Rhs is AllocateArray allocateArray) {
        var rhs = (TypeRhs)Rhs;
        allocateArray.ArrayDimensions.ForEach(ee =>
          ExpressionTester.CheckIsCompilable(resolver, reporter, ee, codeContext));
        if (allocateArray.ElementInit != null) {
          ExpressionTester.CheckIsCompilable(resolver, reporter, allocateArray.ElementInit, codeContext);
        }

        if (allocateArray.InitDisplay != null) {
          allocateArray.InitDisplay.ForEach(ee =>
            ExpressionTester.CheckIsCompilable(resolver, reporter, ee, codeContext));
        }
      } else if (Rhs is AllocateClass allocateClass) {
        if (allocateClass.InitCall != null) {
          var callee = allocateClass.InitCall.Method;
          if (callee.IsGhost) {
            reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_assignment_to_ghost_constructor_only_in_ghost,
              allocateClass.InitCall, "the result of a ghost constructor can only be assigned to a ghost variable");
          }
          for (var i = 0; i < allocateClass.InitCall.Args.Count; i++) {
            if (!callee.Ins[i].IsGhost) {
              ExpressionTester.CheckIsCompilable(resolver, reporter, allocateClass.InitCall.Args[i], codeContext);
            }
          }
        }
      }
    }
  }
}