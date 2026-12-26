using System.Collections.Generic;

namespace Microsoft.Dafny;

/// <summary>
/// Looks for every non-ghost comprehensions, and if they are using a subset type,
/// check that the subset constraint is compilable. If it is not compilable, raises an error,
/// unless the values of the bound variable come from a collection whose elements already have the subset type.
/// This does not look at the members of classes, traits, and iterators. That is harmless, because the check
/// of the bounds (ComprehensionExpr.UncompilableBoundVars) applies everywhere and has already rejected every
/// compiled comprehension that would have to evaluate a ghost constraint
/// (https://github.com/erniecohen/dafny/issues/888).
/// </summary>
public class SubsetConstraintGhostChecker : ProgramTraverser {
  private class FirstErrorCollector : ErrorReporter {
    public DafnyDiagnostic FirstCollectedDiagnostic = null;
    public bool Collected;

    public override bool MessageCore(DafnyDiagnostic dafnyDiagnostic) {
      if (!Collected && dafnyDiagnostic.Level == ErrorLevel.Error) {
        FirstCollectedDiagnostic = dafnyDiagnostic;
        Collected = true;
      }
      return true;
    }

    public override int Count(ErrorLevel level) {
      return level == ErrorLevel.Error && Collected ? 1 : 0;
    }

    public override int CountExceptVerifierAndCompiler(ErrorLevel level) {
      return Count(level);
    }

    public FirstErrorCollector(DafnyOptions options) : base(options) {
    }
  }

  public ErrorReporter reporter;

  public SubsetConstraintGhostChecker(ErrorReporter reporter) {
    this.reporter = reporter;
  }

  protected override ContinuationStatus OnEnter(Statement stmt, string field, object parent) {
    return stmt != null && stmt.IsGhost ? skip : ok;
  }

  protected override ContinuationStatus OnEnter(MemberDecl memberDecl, string field, object parent) {
    // Includes functions and methods as well.
    // Ghost functions can have a compiled implementation.
    // We want to recurse only on the by method, not on the sub expressions of the function
    if (memberDecl == null || !memberDecl.IsGhost) { return ok; }
    if (memberDecl is Function f) {
      if (f.ByMethodDecl != null && Traverse(f.ByMethodDecl, "ByMethodDecl", f)) { return stop; }
      if (f.ByMethodDecl == null || f.ByMethodDecl.Body != f.ByMethodBody) {
        if (f.ByMethodBody != null && Traverse(f.ByMethodBody, "ByMethodBody", f)) { return stop; }
      }
    }
    return skip;
  }

  private bool IsFieldSpecification(string field, object parent) {
    return field != null && parent != null && (
      (parent is Statement && field == "SpecificationSubExpressions") ||
      (parent is Function && (field is "Req.E" or "Reads.E" or "Ens.E" or "Decreases.Expressions")) ||
      (parent is Method && (field is "Req.E" or "Reads.E" or "Mod.E" or "Ens.E" or "Decreases.Expressions"))
    );
  }

  public override bool Traverse(Expression expr, string field, object parent) {
    if (expr == null) {
      return false;
    }
    if (IsFieldSpecification(field, parent)) {
      return false;
    }
    // Since we skipped ghost code, the code has to be compiled here. 
    if (expr is not ComprehensionExpr e) {
      return base.Traverse(expr, field, parent);
    }

    if (e is not (QuantifierExpr or SetComprehension or MapComprehension)) {
      return base.Traverse(e, field, parent);
    }

    for (var i = 0; i < e.BoundVars.Count; i++) {
      var boundVar = e.BoundVars[i];
      if (boundVar.Type.NormalizeExpandKeepConstraints().AsRedirectingType is not ((SubsetTypeDecl or NewtypeDecl)
          and var declWithConstraints)) {
        continue;
      }

      if (declWithConstraints.ConstraintIsCompilable) {
        continue;
      }

      if (e.Bounds?[i] is CollectionBoundedPool collectionPool && collectionPool.IsCompilable(boundVar.Type)) {
        // Since the constraint is not compilable, this says that the elements of the collection already have the type of the
        // bound variable. So, there is nothing to check at run time.
        continue;
      }

      var relatedInformation = new List<DafnyRelatedInformation>();
      if (declWithConstraints.Constraint != null && declWithConstraints.Constraint.Origin.line != 0) {
        var errorCollector = new FirstErrorCollector(reporter.Options);
        ExpressionTester.CheckIsCompilable(null, errorCollector, declWithConstraints.Constraint,
          new CodeContextWrapper(declWithConstraints, true));
        if (errorCollector.Collected) {
          relatedInformation.Add(new DafnyRelatedInformation(errorCollector.FirstCollectedDiagnostic.Range,
            errorCollector.FirstCollectedDiagnostic.ErrorId, errorCollector.FirstCollectedDiagnostic.MessageParts));
        }
      }
      reporter.MessageCore(new DafnyDiagnostic(MessageSource.Resolver, "ConstraintIsNotCompilable",
        boundVar.ReportingRange, ["{0} is a {1} and its constraint is not compilable, hence it cannot yet be used as the type of a bound variable in {2}.",
          boundVar.Type.ToString(),
          declWithConstraints.WhatKind,
          e.WhatKind],
        ErrorLevel.Error, relatedInformation));
    }
    return base.Traverse(e, field, parent);
  }
}
