using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

class DetectUnsoundFunctionReferencesVisitor : ResolverBottomUpVisitor {
  private readonly ICallable context;
  private bool doDecreasesChecks;
  private DetectUnsoundFunctionReferencesVisitor(ModuleResolver resolver, ICallable context)
    : base(resolver) {
    Contract.Requires(resolver != null);
    Contract.Requires(context != null);
    this.context = context;
  }

  public static void Check(Function function, ModuleResolver resolver) {
    var visitor = new DetectUnsoundFunctionReferencesVisitor(resolver, function);
    visitor.doDecreasesChecks = false;
    visitor.Visit(function);
    visitor.doDecreasesChecks = true;
    visitor.Visit(function.Decreases.Expressions);
  }

  /// <summary>
  /// The "decreases" clause of a method or lemma is evaluated to decide whether a call to it terminates, so, like that of
  /// a function, it is not allowed to use what the method or lemma is needed to prove.
  /// </summary>
  public static void CheckDecreases(MethodOrConstructor method, ModuleResolver resolver) {
    var visitor = new DetectUnsoundFunctionReferencesVisitor(resolver, method) { doDecreasesChecks = true };
    visitor.Visit(method.Decreases.Expressions);
  }

  protected override void VisitOneStmt(Statement stmt) {
    if (doDecreasesChecks && !resolver.Options.Get(CommonOptionBag.LegacyHeapAssumptions) &&
        stmt is CallStmt callStmt && ModuleDefinition.InSameSCC(context, callStmt.Method)) {
      var msg = context == callStmt.Method
        ? $"a decreases clause is not allowed to call the enclosing {context.WhatKind}"
        : $"the decreases clause of {context.WhatKind} '{context.NameRelativeToModule}' is not allowed to call '{callStmt.Method}', " +
          "because they are mutually recursive";
      resolver.reporter.Error(MessageSource.Resolver, callStmt.Origin, msg);
    }
  }

  protected override void VisitOneExpr(Expression expr) {
    // A function's own decreases clause is also visited with !doDecreasesChecks
    if ((!doDecreasesChecks || context is MethodOrConstructor) && expr is MemberSelectExpr { Member: Function fn } && ModuleDefinition.InSameSCC(context, fn)) {
      resolver.reporter.Error(MessageSource.Resolver, expr.Origin,
        "cannot use naked function in recursive setting. Possible solution: eta expansion.");
    }

    if (doDecreasesChecks && expr is FunctionCallExpr callExpr && ModuleDefinition.InSameSCC(context, callExpr.Function)) {
      string msg;
      if (context == callExpr.Function) {
        msg = "a decreases clause is not allowed to call the enclosing function";
      } else {
        msg = $"the decreases clause of {context.WhatKind} '{context.NameRelativeToModule}' is not allowed to call '{callExpr.Function}', " +
              "because they are mutually recursive";
      }

      resolver.reporter.Error(MessageSource.Resolver, callExpr.Origin, msg);
    }
  }
}
