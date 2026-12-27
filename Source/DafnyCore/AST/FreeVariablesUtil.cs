using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny {
  public static class FreeVariablesUtil {
    /// <summary>
    /// Returns true iff
    ///   (if 'v' is non-null) 'v' occurs as a free variable in 'expr' or
    ///   (if 'lookForReceiver' is true) 'this' occurs in 'expr'.
    /// </summary>
    public static bool ContainsFreeVariable(Expression expr, bool lookForReceiver, IVariable v) {
      Contract.Requires(expr != null);
      Contract.Requires(lookForReceiver || v != null);

      if (expr is ThisExpr) {
        return lookForReceiver;
      } else if (expr is IdentifierExpr) {
        IdentifierExpr e = (IdentifierExpr)expr;
        return e.Var == v;
      } else {
        return Contract.Exists(expr.SubExpressions, ee => ContainsFreeVariable(ee, lookForReceiver, v));
      }
    }

    public static ISet<IVariable> ComputeFreeVariables(DafnyOptions options, Expression expr) {
      Contract.Requires(expr != null);
      ISet<IVariable> fvs = new HashSet<IVariable>();
      ComputeFreeVariables(options, expr, fvs);
      return fvs;
    }
    public static void ComputeFreeVariables(DafnyOptions options, Expression expr, ISet<IVariable> fvs) {
      Contract.Requires(expr != null);
      Contract.Requires(fvs != null);
      bool dontCare0 = false, dontCare1 = false;
      Type dontCareT = null;
      var dontCareHeapAt = new HashSet<Label>();
      ComputeFreeVariables(options, expr, fvs, ref dontCare0, ref dontCare1, dontCareHeapAt, ref dontCareT, false);
    }
    public static void ComputeFreeVariables(DafnyOptions options, Expression expr, ISet<IVariable> fvs, ref bool usesHeap, bool includeStatements = false) {
      Contract.Requires(expr != null);
      Contract.Requires(fvs != null);
      bool dontCare1 = false;
      Type dontCareT = null;
      var dontCareHeapAt = new HashSet<Label>();
      ComputeFreeVariables(options, expr, fvs, ref usesHeap, ref dontCare1, dontCareHeapAt, ref dontCareT, includeStatements);
    }
    public static void ComputeFreeVariables(DafnyOptions options, Expression expr,
      ISet<IVariable> fvs,
      ref bool usesHeap, ref bool usesOldHeap, ISet<Label> freeHeapAtVariables, ref Type usesThis,
      bool includeStatements) {
      Contract.Requires(expr != null);

      if (expr is ThisExpr) {
        Contract.Assert(expr.Type != null);
        usesThis = expr.Type;
        return;
      } else if (expr is IdentifierExpr) {
        var e = (IdentifierExpr)expr;
        fvs.Add(e.Var);
        return;
      } else if (expr is MemberSelectExpr) {
        var e = (MemberSelectExpr)expr;
        if (e.Member is not Field { IsMutable: false }) {
          usesHeap = true;
        }
        if (e.AtLabel != null) {
          freeHeapAtVariables.Add(e.AtLabel);
        } else if (e.Member is TwoStateFunction or TwoStateLemma) {
          usesOldHeap = true; // an unlabeled two-state member is applied to the previous heap
        }
      } else if (expr is SeqSelectExpr) {
        var e = (SeqSelectExpr)expr;
        if (e.Seq.Type.IsArrayType) {
          usesHeap = true;
        }
      } else if (expr is SeqUpdateExpr) {
        var e = (SeqUpdateExpr)expr;
        if (e.Seq.Type.IsArrayType) {
          usesHeap = true;
        }
      } else if (expr is MultiSelectExpr) {
        usesHeap = true;
      } else if (expr is FunctionCallExpr) {
        var e = (FunctionCallExpr)expr;
        if (e.Function == null || e.Function.ReadsHeap) {
          usesHeap = true;
        }
        if (e.AtLabel != null) {
          freeHeapAtVariables.Add(e.AtLabel);
        } else if (e.Function is TwoStateFunction) {
          usesOldHeap = true; // the translation of the call passes the previous heap
        }
      } else if (expr is LemmaResultExpr lemmaResultExpr) {
        if (lemmaResultExpr.Lemma.PostconditionUsesHeap(options)) {
          usesHeap = true; // the result is chosen among the values that satisfy the postcondition in the current heap
        }
      } else if (expr is UnchangedExpr) {
        var e = (UnchangedExpr)expr;
        // Note, we don't have to look out for const fields here, because const fields
        // are not allowed in unchanged expressions.
        usesHeap = true;
        if (e.AtLabel == null) {
          usesOldHeap = true;
        } else {
          freeHeapAtVariables.Add(e.AtLabel);
        }
      } else if (expr is ApplyExpr) {
        usesHeap = true; // because the translation of an ApplyExpr always throws in the heap variable
      } else if (expr is UnaryOpExpr) {
        var e = (UnaryOpExpr)expr;
        if (e.Op == UnaryOpExpr.Opcode.Fresh) {
          var f = (FreshExpr)e;
          if (f.AtLabel == null) {
            usesOldHeap = true;
          } else {
            freeHeapAtVariables.Add(f.AtLabel);
          }
        } else if (e.Op == UnaryOpExpr.Opcode.Allocated) {
          usesHeap = true;
        }
      } else if (expr is ComprehensionExpr comprehension) {
        if (RangesOverAllocatedValues(comprehension)) {
          usesHeap = true;
        }
      } else if (expr is SeqConstructionExpr seqConstruction) {
        if (!seqConstruction.Initializer.Type.IsArrowTypeWithoutReadEffects) {
          usesHeap = true; // the translation applies the initializer in the current heap
        }
      }

      // visit subexpressions
      bool uHeap = false, uOldHeap = false;
      Type uThis = null;
      if (expr is StmtExpr stmtExpr && includeStatements) {
        var statementFvs = new HashSet<IVariable>();
        var statementHeapAt = new HashSet<Label>();
        foreach (var subExpression in stmtExpr.S.SubExpressionsIncludingTransitiveSubStatements) {
          ComputeFreeVariables(options, subExpression, statementFvs, ref uHeap, ref uOldHeap, statementHeapAt, ref uThis, includeStatements);
        }
        // Resolved identities distinguish proof locals and local labels from outer captures.
        // A statement binder has no scope in the expression following the statement.
        foreach (var statement in stmtExpr.S.DescendantsAndSelf) {
          statementFvs.ExceptWith(StatementBoundVariables(statement));
          if (statement is LabeledStatement labeled) {
            statementHeapAt.ExceptWith(labeled.Labels);
          }
        }
        fvs.UnionWith(statementFvs);
        freeHeapAtVariables.UnionWith(statementHeapAt);
      }
      foreach (var subExpression in expr.SubExpressions) {
        ComputeFreeVariables(options, subExpression, fvs, ref uHeap, ref uOldHeap, freeHeapAtVariables, ref uThis, includeStatements);
      }
      Contract.Assert(usesThis == null || uThis == null || usesThis.Equals(uThis));
      usesThis = usesThis ?? uThis;
      var asOldExpr = expr as OldExpr;
      if (asOldExpr != null) {
        uHeap |= RangesOverPreviouslyAllocatedValues(options, asOldExpr.Expr);
      }
      if (asOldExpr != null && asOldExpr.AtLabel == null) {
        usesOldHeap |= uHeap | uOldHeap;
      } else if (asOldExpr != null) {
        if (uHeap) {  // if not, then there was no real point in using an "old" expression
          freeHeapAtVariables.Add(asOldExpr.AtLabel);
        }
        usesOldHeap |= uOldHeap;
      } else {
        usesHeap |= uHeap;
        usesOldHeap |= uOldHeap;
      }

      if (expr is LetExpr) {
        var e = (LetExpr)expr;
        foreach (var v in e.BoundVars) {
          fvs.Remove(v);
        }
      } else if (expr is ComprehensionExpr) {
        var e = (ComprehensionExpr)expr;
        foreach (var v in e.BoundVars) {
          fvs.Remove(v);
        }
      } else if (expr is MatchExpr me) {
        foreach (var v in me.Cases.SelectMany(c => c.Arguments)) {
          fvs.Remove(v);
        }
      } else if (expr is NestedMatchExpr nestedMatchExpr) {
        foreach (var v in nestedMatchExpr.Cases.
                   SelectMany(c => c.Pat.DescendantsAndSelf).
                   OfType<IdPattern>().Where(id => id.Arguments == null).
                   Select(id => id.BoundVar)) {
          fvs.Remove(v);
        }
      }
    }

    /// <summary>
    /// Says whether the meaning of the quantifier or comprehension "e" depends on which values are allocated,
    /// even if it reads no field.  It does when one of its bound variables has no bound that is independent
    /// of the allocation state:  the translator then lets that variable range over the values allocated in
    /// the current heap (see its uses of PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc), so the translation
    /// mentions the heap.
    ///
    /// A lambda expression has no bounds, and no comprehension has any before bounds discovery.  The answer
    /// is then "no".
    /// </summary>
    public static bool RangesOverAllocatedValues(ComprehensionExpr e) {
      if (e is LambdaExpr || e.Bounds == null) {
        return false;
      }
      return BoundedPool.HasBounds(e.Bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc).Contains(false);
    }

    /// <summary>
    /// Says whether the meaning of "expr", which is evaluated in a previous state, depends on which values are
    /// allocated there because a quantifier or comprehension in it ranges over them.  In a previous state, that
    /// does not depend on the bounds, since a bound may hold values that were allocated later (see
    /// ExpressionTranslator.FreeOfAlloc).
    /// </summary>
    public static bool RangesOverPreviouslyAllocatedValues(DafnyOptions options, Expression expr) {
      return !options.Get(CommonOptionBag.LegacyOldStateDomains) && Contains(expr);

      static bool Contains(Expression e) {
        return e is ComprehensionExpr and not LambdaExpr && ((ComprehensionExpr)e).BoundVars.Any(bv => bv.Type.MayShowReferences) ||
               e.SubExpressions.Any(Contains);
      }
    }

    private static IEnumerable<IVariable> StatementBoundVariables(Statement statement) {
      switch (statement) {
        case VarDeclStmt varDecl:
          return varDecl.Locals;
        case VarDeclPattern pattern:
          return pattern.LocalVars;
        case ForallStmt forall:
          return forall.BoundVars;
        case ForLoopStmt loop:
          return new[] { loop.LoopIndex };
        case MatchStmt match:
          return match.Cases.SelectMany(c => c.Arguments ?? new List<BoundVar>());
        case NestedMatchStmt { Flattened: { } flattened }:
          return flattened.DescendantsAndSelf.SelectMany(StatementBoundVariables);
        case NestedMatchStmt nestedMatch:
          return nestedMatch.Cases.SelectMany(c => c.Pat.DescendantsAndSelf).
            OfType<IdPattern>().Where(id => id.Arguments == null).Select(id => id.BoundVar);
        case IfStmt { IsBindingGuard: true, Guard: ExistsExpr guard }:
          return guard.BoundVars;
        case AlternativeStmt alternative:
          return alternative.Alternatives.Where(a => a.IsBindingGuard).
            SelectMany(a => ((ExistsExpr)a.Guard).BoundVars);
        case AlternativeLoopStmt alternativeLoop:
          return alternativeLoop.Alternatives.Where(a => a.IsBindingGuard).
            SelectMany(a => ((ExistsExpr)a.Guard).BoundVars);
        default:
          return Enumerable.Empty<IVariable>();
      }
    }
  }
}