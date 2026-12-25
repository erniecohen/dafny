using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using DafnyIdentifierExpr = Microsoft.Dafny.IdentifierExpr;
using BoogieIdentifierExpr = Microsoft.Boogie.IdentifierExpr;

namespace Microsoft.Dafny;

public static class OpaqueBlockVerifier {
  public static void EmitBoogie(BoogieGenerator generator, OpaqueBlock block, BoogieStmtListBuilder builder,
    Variables locals, BoogieGenerator.ExpressionTranslator etran, IMethodCodeContext codeContext) {

    var legacyFrames = generator.Options.Get(CommonOptionBag.LegacyOpaqueBlockFrames);
    if (!legacyFrames || generator.ChecksReadsInStatementParts) {
      generator.CheckFrameWellFormed(generator.StatementPartWFOptions(etran), block.Modifies.Expressions, locals, builder, etran);
    }
    if (!legacyFrames && block.Modifies.Expressions.Any()) {
      // The modifies clause denotes locations in the state before the body, as in the frame condition assumed after the
      // block, so check it there (https://github.com/erniecohen/dafny/issues/849).
      CheckModifiesClause(builder);
    }

    var blockBuilder = new BoogieStmtListBuilder(generator, builder.Options, builder.Context);

    var bodyTranslator = GetBodyTranslator(generator, block, locals, etran, blockBuilder);
    var prevDefiniteAssignmentTrackers = generator.DefiniteAssignmentTrackers;
    generator.TrStmtList(block.Body, blockBuilder, locals, bodyTranslator, block.EntireRange);
    generator.DefiniteAssignmentTrackers = prevDefiniteAssignmentTrackers;

    var assignedVariables = block.DescendantsAndSelf.
      SelectMany(s => s.GetAssignedLocals()).Select(ie => ie.Var)
      .ToHashSet();
    List<AttributedExpression> totalEnsures = [];

    var variablesUsedInEnsures = block.Ensures.SelectMany(ae => ae.E.DescendantsAndSelf).
      OfType<DafnyIdentifierExpr>().DistinctBy(ie => ie.Var);
    var implicitAssignedIdentifiers =
      variablesUsedInEnsures.Where(v => assignedVariables.Contains(v.Var) && generator.DefiniteAssignmentTrackers.ContainsKey(v.Var.UniqueName));
    foreach (var v in implicitAssignedIdentifiers) {
      var expression = new AttributedExpression(Expression.CreateAssigned(v.Origin, v));
      totalEnsures.Add(expression);
      blockBuilder.Add(generator.Assert(
        v.Origin, etran.TrExpr(expression.E),
        new DefiniteAssignment("variable", v.Var.Name, "here"), builder.Context));
    }

    foreach (var ensure in block.Ensures) {
      totalEnsures.Add(ensure);
      generator.CheckOpaquePostcondition(ensure.Origin, ensure.E,
        new OpaqueEnsuresDescription(), blockBuilder, etran, locals,
        etran.TrAttributes(ensure.Attributes, null));
    }

    BoogieGenerator.ExpressionTranslator beforeBlockExpressionTranslator;
    if (block.Modifies.Expressions.Any()) {
      if (legacyFrames) {
        CheckModifiesClause(blockBuilder);
      }

      var uniqueId = generator.CurrentIdGenerator.FreshId("$Heap_before_opaque");
      var heapAtVariable = locals.GetOrAdd(new Boogie.LocalVariable(block.Origin,
        new TypedIdent(block.Origin, uniqueId, generator.Predef.HeapType)));
      builder.Add(Cmd.SimpleAssign(block.Origin, new Boogie.IdentifierExpr(block.Origin, heapAtVariable), etran.HeapExpr));

      beforeBlockExpressionTranslator = etran.InHeap(new Boogie.IdentifierExpr(Token.NoToken, uniqueId, generator.Predef.HeapType));
    } else {
      beforeBlockExpressionTranslator = etran;
    }

    generator.PathAsideBlock(block.Origin, blockBuilder, builder);

    generator.ApplyModifiesEffect(block, beforeBlockExpressionTranslator, etran, builder, block.Modifies, true, block.IsGhost, block);
    var havocTargets = assignedVariables.Select(v => new BoogieIdentifierExpr(v.Origin, v.UniqueName)).ToList();
    if (!legacyFrames) {
      havocTargets.AddRange(generator.AssignedFieldSurrogates(block));
    }
    havocTargets.AddRange(generator.VariablesUpdatedByYield(block));
    builder.Add(new HavocCmd(Token.NoToken, havocTargets));

    foreach (var ensure in totalEnsures) {
      generator.CheckWellformedAndAssume(ensure.E, new WFOptions(null, false),
        locals, builder, etran, null);
    }

    return;

    void CheckModifiesClause(BoogieStmtListBuilder checkBuilder) {
      generator.CheckFrameSubset(block.Origin, block.Modifies.Expressions, null, null, etran,
        etran.ModifiesFrame(block.Origin), checkBuilder,
        new ModifyFrameSubset("opaque block", block.Modifies.Expressions, codeContext.Modifies.Expressions), null);
    }
  }

  private static BoogieGenerator.ExpressionTranslator GetBodyTranslator(BoogieGenerator generator, OpaqueBlock block, Variables locals,
    BoogieGenerator.ExpressionTranslator etran, BoogieStmtListBuilder blockBuilder) {
    BoogieGenerator.ExpressionTranslator bodyTranslator;
    if (block.Modifies.Expressions.Any()) {
      string modifyFrameName = BoogieGenerator.FrameVariablePrefix + generator.CurrentIdGenerator.FreshId("opaque#");
      generator.DefineFrame(block.Origin, etran.ModifiesFrame(block.Origin), block.Modifies.Expressions, blockBuilder, locals, modifyFrameName);
      bodyTranslator = etran.WithModifiesFrame(modifyFrameName);
    } else {
      bodyTranslator = etran;
    }

    return bodyTranslator;
  }

  class OpaqueEnsuresDescription : ProofObligationDescription {
    public override string SuccessDescription => "ensures always holds";

    public override string FailureDescription => "ensures might not hold";

    public override string ShortDescription => "opaque block ensure clause";
    public override bool IsImplicit => false;
  }
}
