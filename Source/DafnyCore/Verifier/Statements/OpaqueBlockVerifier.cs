using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using Microsoft.Boogie;
using DafnyIdentifierExpr = Microsoft.Dafny.IdentifierExpr;
using BoogieIdentifierExpr = Microsoft.Boogie.IdentifierExpr;

namespace Microsoft.Dafny;

public static class OpaqueBlockVerifier {
  public static void EmitBoogie(BoogieGenerator generator, OpaqueBlock block, BoogieStmtListBuilder builder,
    Variables locals, BoogieGenerator.ExpressionTranslator etran, ICodeContext codeContext) {

    // The body of a function, for one, has no modifies frame, and the Boogie procedure that checks it may not change the
    // heap.  A block there is in a proof, where the resolver allows no statement that changes the heap and no modifies
    // clause (https://github.com/erniecohen/dafny/issues/866).
    var methodCodeContext = codeContext as IMethodCodeContext;
    Contract.Assert(methodCodeContext != null || !block.Modifies.Expressions.Any());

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

    if (methodCodeContext != null) {
      generator.ApplyModifiesEffect(block, beforeBlockExpressionTranslator, etran, builder, block.Modifies, true, block.IsGhost, block);
    }
    var havocTargets = assignedVariables.Select(v => new BoogieIdentifierExpr(v.Origin, v.UniqueName)).ToList();
    if (!legacyFrames) {
      havocTargets.AddRange(generator.AssignedFieldSurrogates(block));
    }
    havocTargets.AddRange(generator.VariablesUpdatedByYield(block));
    builder.Add(new HavocCmd(Token.NoToken, havocTargets));

    // Every other statement in the proof of a function checks what it reads.  In a method with a reads clause, these
    // clauses are translated as they always were; there and here, --consistent-obligation-checks checks them above.
    var ensuresOptions = new WFOptions(null, false).WithReadsChecks(
      methodCodeContext == null && etran.readsFrame != null && !generator.Options.Get(CommonOptionBag.ConsistentObligationChecks));
    foreach (var ensure in totalEnsures) {
      generator.CheckWellformedAndAssume(ensure.E, ensuresOptions, locals, builder, etran, null);
    }

    return;

    void CheckModifiesClause(BoogieStmtListBuilder checkBuilder) {
      generator.CheckFrameSubset(block.Origin, block.Modifies.Expressions, null, null, etran,
        etran.ModifiesFrame(block.Origin), checkBuilder,
        new ModifyFrameSubset("opaque block", block.Modifies.Expressions, methodCodeContext.Modifies.Expressions), null);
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
