#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

public class OpaqueBlock : BlockStmt, ICanResolveNewAndOld, ICloneable<OpaqueBlock> {
  public List<AttributedExpression> Ensures;

  /**
   * Default is empty. Does not assume the method modifies as a default
   */
  public Specification<FrameExpression> Modifies;

  protected OpaqueBlock(Cloner cloner, OpaqueBlock original) : base(cloner, original) {
    Ensures = original.Ensures.Select(cloner.CloneAttributedExpr).ToList();
    Modifies = cloner.CloneSpecFrameExpr(original.Modifies);
  }

  public override IEnumerable<Expression> SpecificationSubExpressions {
    get {
      foreach (var e in Ensures) {
        yield return e.E;
      }
      foreach (var e in Modifies.Expressions!) {
        yield return e.E;
      }
    }
  }

  [SyntaxConstructor]
  public OpaqueBlock(IOrigin origin, List<Statement> body,
    List<AttributedExpression> ensures,
    Specification<FrameExpression> modifies, List<Label> labels, Attributes? attributes = null)
    : base(origin, body, labels, attributes) {
    Ensures = ensures;
    Modifies = modifies;
  }

  public override void GenResolve(INewOrOldResolver resolver, ResolutionContext resolutionContext) {
    LegacySubstitution = resolver.Options.Get(CommonOptionBag.LegacyStatementSubstitution);

    resolver.Scope.PushMarker();
    foreach (Statement ss in Body) {
      resolver.ResolveStatementWithLabels(ss, resolutionContext);
    }
    resolver.Scope.PopMarker();

    resolver.ResolveAttributes(Modifies, resolutionContext);
    foreach (var fe in Modifies.Expressions!) {
      resolver.ResolveFrameExpression(fe, FrameExpressionUse.Modifies, resolutionContext);
    }
    if (Modifies.Expressions.Count != 0 && CodeContextWrapper.Unwrap(resolutionContext.CodeContext) is not IMethodCodeContext) {
      // Outside of a method, a block can only be in a proof, and no statement in a proof may change the heap. In a method,
      // the clause is allowed also in a proof, and checked against the frame of the method. Elsewhere there is no such
      // frame (https://github.com/erniecohen/dafny/issues/866). This is not checked in ResolveGhostness, because that is
      // not called for the proofs in the value of a constant.
      resolver.Reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_opaque_block_outside_method_may_not_use_modifies,
        Modifies.Expressions[0].Origin,
        "an opaque block outside of a method is not allowed to use 'modifies' clauses");
    }

    foreach (var ensure in Ensures) {
      resolver.ResolveAttributes(ensure, resolutionContext);
      resolver.ResolveExpression(ensure.E, resolutionContext);
      resolver.ConstrainTypeExprBool(ensure.E, "Postcondition must be a boolean (got {0})");
    }
    base.GenResolve(resolver, resolutionContext);
  }

  public override void ResolveGhostness(ModuleResolver resolver, ErrorReporter reporter, bool mustBeErasable,
    ICodeContext codeContext, string? proofContext,
    bool allowAssumptionVariables, bool inConstructorInitializationPhase) {
    base.ResolveGhostness(resolver, reporter, mustBeErasable, codeContext, proofContext, allowAssumptionVariables,
      inConstructorInitializationPhase);
    if (reporter.Options.Get(CommonOptionBag.OpaqueBlockContracts)) {
      // Unlike other blocks, the block is not ghost because its statements are: like that of a call, its effect on the
      // code after it does not depend on its body.
      IsGhost = mustBeErasable;
    }
  }

  /// <summary>
  /// True if the block compiles to nothing, because its statements are all ghost or it has none.
  /// </summary>
  public bool CompilesToNothing => Body.All(s => s.IsGhost || s is OpaqueBlock { CompilesToNothing: true });

  public new OpaqueBlock Clone(Cloner cloner) {
    return new OpaqueBlock(cloner, this);
  }
}