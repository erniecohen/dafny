using System.Collections.Generic;
using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

class CheckLocalityVisitor : ResolverBottomUpVisitor {
  readonly ICodeContext codeContext;
  public CheckLocalityVisitor(ModuleResolver resolver, ICodeContext codeContext)
    : base(resolver) {
    Contract.Requires(resolver != null);
    Contract.Requires(codeContext != null);
    this.codeContext = codeContext;
  }
  protected override void VisitOneExpr(Expression expr) {
    if (expr is StmtExpr) {
      var e = (StmtExpr)expr;
      resolver.ComputeGhostInterest(e.S, true, "a statement expression", codeContext);
      if (codeContext.IsGhost && !resolver.Options.Get(CommonOptionBag.LegacyResolverChecks)) {
        // in a non-ghost context, the call above has reported these
        RejectProduceStatements(e.S);
      }
    } else if (expr is LetExpr) {
      var e = (LetExpr)expr;
      if (codeContext.IsGhost) {
        foreach (var bv in e.BoundVars) {
          bv.MakeGhost();
        }
      }
    }
  }

  /// <summary>
  /// Report the return and yield statements in "stmt", the statement of a statement expression. Such a statement
  /// would leave the enclosing method in the middle of an expression, and the checks that follow would not be made.
  /// (The expressions in "stmt" need not be searched, because this visitor visits them separately.)
  /// </summary>
  private void RejectProduceStatements(Statement stmt) {
    if (stmt is ProduceStmt) {
      var kind = stmt is YieldStmt ? "yield" : "return";
      resolver.Reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_produce_statement_not_allowed_in_ghost, stmt,
        "{0} statement is not allowed in a statement expression", kind);
    }
    foreach (var subStatement in stmt.SubStatements) {
      RejectProduceStatements(subStatement);
    }
  }

  protected override void VisitOneStmt(Statement stmt) {
    switch (stmt) {
      case CalcStmt calc: {
          foreach (var h in calc.Hints) {
            resolver.CheckLocalityUpdates(h, new HashSet<LocalVariable>(), "a hint");
          }

          break;
        }
      case BlockByProofStmt blockByProofStmt:
        resolver.CheckLocalityUpdates(blockByProofStmt.Proof, new HashSet<LocalVariable>(), "a by block");
        break;
      case ForallStmt { Body: not null } forall:
        resolver.CheckLocalityUpdates(forall.Body, new HashSet<LocalVariable>(), "a forall statement");
        break;
    }
  }
}