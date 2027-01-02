using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using DafnyCore.Verifier;
using Microsoft.Boogie;
using Bpl = Microsoft.Boogie;
using BplParser = Microsoft.Boogie.Parser;
using static Microsoft.Dafny.Util;
using PODesc = Microsoft.Dafny.ProofObligationDescription;

namespace Microsoft.Dafny {
  public partial class BoogieGenerator {

    private void TrPredicateStmt(PredicateStmt stmt, BoogieStmtListBuilder builder,
      Variables locals, ExpressionTranslator etran) {
      Contract.Requires(stmt != null);
      Contract.Requires(builder != null);
      Contract.Requires(locals != null);
      Contract.Requires(etran != null);

      fuelContext = FuelSetting.ExpandFuelContext(stmt.Attributes, stmt.Origin, fuelContext, reporter);
      if (stmt is AssertStmt || options.DisallowSoundnessCheating) {
        TrAssertStmt(stmt, builder, locals, etran);
      } else if (stmt is ExpectStmt expectStmt) {
        TrExpectStmt(builder, locals, etran, expectStmt);
      } else if (stmt is AssumeStmt assumeStmt) {
        TrAssumeStmt(assumeStmt, builder, locals, etran);
      }
      fuelContext = FuelSetting.PopFuelContext();
    }

    private void TrAssumeStmt(AssumeStmt assumeStmt, BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran) {
      AddComment(builder, assumeStmt, "assume statement");
      stmtContext = StmtType.ASSUME;
      TrStmt_CheckWellformed(assumeStmt.Expr, builder, locals, etran, false);
      builder.Add(TrAssumeCmdWithDependencies(etran, assumeStmt.Origin, assumeStmt.Expr, "assume statement", true,
        etran.TrAttributes(assumeStmt.Attributes, null)));
      stmtContext = StmtType.NONE; // done with translating assume stmt.
      if (options.TestGenOptions.Mode != TestGenerationOptions.Modes.None) {
        builder.AddCaptureState(assumeStmt);
      }
    }

    private void TrExpectStmt(BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran, ExpectStmt expectStmt) {
      AddComment(builder, expectStmt, "expect statement");
      stmtContext = StmtType.ASSUME;
      TrStmt_CheckWellformed(expectStmt.Expr, builder, locals, etran, false);

      // Need to check the message is well-formed, assuming the expected expression
      // does NOT hold:
      //
      // if Not(TrExpr[[ s.Expr ]]) {
      //  CheckWellformed[[ s.Message ]]
      //  assume false;
      // }
      BoogieStmtListBuilder thnBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      TrStmt_CheckWellformed(expectStmt.Message, thnBuilder, locals, etran, false);
      thnBuilder.Add(TrAssumeCmd(expectStmt.Origin, new Bpl.LiteralExpr(expectStmt.Origin, false),
        etran.TrAttributes(expectStmt.Attributes, null)));
      Bpl.StmtList thn = thnBuilder.Collect(expectStmt.Origin);
      builder.Add(new Bpl.IfCmd(expectStmt.Origin, Bpl.Expr.Not(etran.TrExpr(expectStmt.Expr)), thn, null, null));

      stmtContext = StmtType.NONE; // done with translating expect stmt.
    }

    public void TrAssertStmt(PredicateStmt stmt, BoogieStmtListBuilder builder, Variables locals,
      ExpressionTranslator etran) {
      var stmtBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      var defineFuel = DefineFuelConstant(stmt.Origin, stmt.Attributes, stmtBuilder, etran);
      var b = defineFuel ? stmtBuilder : builder;
      stmtContext = StmtType.ASSERT;
      AddComment(b, stmt, "assert statement");
      TrStmt_CheckWellformed(stmt.Expr, b, locals, etran, false);

      var hiddenProof = false;
      BoogieStmtListBuilder proofBuilder = null;
      var assertStmt = stmt as AssertStmt;
      if (assertStmt is { Label: not null }) {
        hiddenProof = true;
        proofBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
        AddComment(proofBuilder, stmt, "assert statement proof");
      }
      proofBuilder ??= b;

      var splitHappened = TrAssertCondition(stmt, etran, proofBuilder);

      if (hiddenProof) {
        PathAsideBlock(stmt.Origin, proofBuilder, b);
      }

      stmtContext = StmtType.NONE; // done with translating assert stmt
      if (splitHappened || hiddenProof) {
        if (assertStmt is { Label: not null }) {
          // make copies of the variables used in the assertion
          var name = "$Heap_at_" + assertStmt.Label.AssignUniqueId(CurrentIdGenerator);
          var heapAt = locals.GetOrAdd(new Bpl.LocalVariable(stmt.Origin, new Bpl.TypedIdent(stmt.Origin, name, Predef.HeapType)));
          var heapReference = new Bpl.IdentifierExpr(stmt.Origin, heapAt);
          b.Add(Bpl.Cmd.SimpleAssign(stmt.Origin, heapReference, etran.HeapExpr));
          var substMap = new Dictionary<IVariable, Expression>();
          var copiesAllMutableState = !options.Get(CommonOptionBag.LegacyLabelState);
          var previousTrackers = DefiniteAssignmentTrackers;
          foreach (var v in FreeVariablesUtil.ComputeFreeVariables(options, assertStmt.Expr)) {
            if (copiesAllMutableState ? v.IsMutable : v is LocalVariable) {
              var vcopy = new LocalVariable(stmt.Origin, string.Format("##{0}#{1}", name, v.Name), v.Type,
                v.IsGhost);
              vcopy.type = vcopy.SafeSyntacticType; // resolve local here
              IdentifierExpr ie = new IdentifierExpr(vcopy.Origin,
                vcopy.AssignUniqueName(CurrentDeclaration.IdGenerator));
              ie.Var = vcopy;
              ie.Type = ie.Var.Type; // resolve ie here
              substMap.Add(v, ie);
              locals.GetOrAdd(new Bpl.LocalVariable(vcopy.Origin,
                new Bpl.TypedIdent(vcopy.Origin, vcopy.AssignUniqueName(CurrentDeclaration.IdGenerator),
                  TrType(vcopy.Type))));
              b.Add(Bpl.Cmd.SimpleAssign(stmt.Origin, TrVar(stmt.Origin, vcopy), TrVar(stmt.Origin, v)));
              if (GetDefiniteAssignmentTracker(v) is { } tracker) {
                // For assigned(v), in which v is replaced by its copy
                DefiniteAssignmentTrackers = DefiniteAssignmentTrackers.Add(vcopy.UniqueName, tracker);
              }
            }
          }

          var exprToBeRevealed = Substitute(assertStmt.Expr, null, substMap);
          var etr = new ExpressionTranslator(etran, heapReference);
          if (copiesAllMutableState) {
            CopyAssignedTrackers(exprToBeRevealed, etr, name, b, locals);
            // "old" does not refer to the copy of the heap
            etr = etr.WithOld(etran.Old);
          }
          assertStmt.Label.E = etr.TrExpr(exprToBeRevealed);
          DefiniteAssignmentTrackers = previousTrackers;
        } else if (!defineFuel) {
          // Adding the assume stmt, resetting the stmtContext
          stmtContext = StmtType.ASSUME;
          adjustFuelForExists = true;
          b.Add(TrAssumeCmdWithDependencies(etran, stmt.Origin, stmt.Expr, "assert statement", true));
          stmtContext = StmtType.NONE;
        }
      }

      if (defineFuel) {
        var ifCmd = new Bpl.IfCmd(stmt.Origin, null, b.Collect(stmt.Origin), null,
          null); // BUGBUG: shouldn't this first append "assume false" to "b"? (use PathAsideBlock to do this)  --KRML
        builder.Add(ifCmd);
        // Adding the assume stmt, resetting the stmtContext
        stmtContext = StmtType.ASSUME;
        adjustFuelForExists = true;
        builder.Add(TrAssumeCmdWithDependencies(etran, stmt.Origin, stmt.Expr, "assert statement", true));
        stmtContext = StmtType.NONE;
      }

      if (options.TestGenOptions.Mode != TestGenerationOptions.Modes.None) {
        builder.AddCaptureState(stmt);
      }
    }

    /// <summary>
    /// For each "assigned(...)" in "expr", make a copy, for the label "heapName", of the definite-assignment tracker that
    /// it denotes, and let it denote the copy from here on.
    /// </summary>
    private void CopyAssignedTrackers(Expression expr, ExpressionTranslator etran, string heapName,
      BoogieStmtListBuilder builder, Variables locals) {
      var collector = new AssignedExprCollector();
      collector.Visit(expr);
      var trackers = collector.AssignedExprs.Select(etran.TrExpr).OfType<Bpl.IdentifierExpr>()
        .DistinctBy(tracker => tracker.Name).ToList();
      foreach (var tracker in trackers) {
        var copy = new Bpl.IdentifierExpr(tracker.tok, locals.GetOrAdd(new Bpl.LocalVariable(tracker.tok,
          new Bpl.TypedIdent(tracker.tok, $"##{heapName}#{tracker.Name}", Bpl.Type.Bool))));
        builder.Add(Bpl.Cmd.SimpleAssign(tracker.tok, copy, tracker));
        DefiniteAssignmentTrackers = DefiniteAssignmentTrackers.SetItems(DefiniteAssignmentTrackers
          .Where(entry => entry.Value.Name == tracker.Name)
          .Select(entry => KeyValuePair.Create(entry.Key, copy)));
      }
    }

    private class AssignedExprCollector : BottomUpVisitor {
      public List<Expression> AssignedExprs { get; } = [];

      protected override void VisitOneExpr(Expression expr) {
        if (expr is UnaryOpExpr { ResolvedOp: UnaryOpExpr.ResolvedOpcode.Assigned }) {
          AssignedExprs.Add(expr);
        }
      }
    }

    private bool TrAssertCondition(PredicateStmt stmt,
      ExpressionTranslator etran, BoogieStmtListBuilder proofBuilder) {

      var (errorMessage, successMessage) = CustomErrorMessage(stmt.Attributes);
      bool splitHappened;
      List<SplitExprInfo> splits;
      // Under --statement-expression-conclusions, the checked condition keeps the conclusions of the
      // statement expressions inside it (StatementConclusionSubstituter).  TrAssertStmt checked the
      // well-formedness of stmt.Expr just before, with this etran, which is what makes them hold.
      // Only for an assert statement of a body, in the current heap: not inside old, and not inside
      // the statement of a statement expression, which may run in another heap.
      var condition = stmt.Expr;
      if (options.Get(CommonOptionBag.StatementExpressionConclusions) && !etran.UsesOldHeap &&
          statementExpressionDepth == 0 && StatementConclusionSubstituter.Applies(condition, options)) {
        condition = StatementConclusionSubstituter.Rewrite(condition, true, options);
      }
      if (options.Get(CommonOptionBag.ConsistentObligationChecks)) {
        var lowering = LowerProposition(proofBuilder.Context, condition, etran,
          preparation: ObligationPreparation.CheckedExpression);
        splits = lowering.Pieces.ToList();
        splitHappened = lowering.SplitHappened;
      } else {
        // TrAssertStmt assumed the call facts of stmt.Expr, with this etran, after checking its
        // well-formedness.  Not for an expect statement, and not for a condition that was rewritten.
        var followsCanCalls = stmt is AssertStmt && ReferenceEquals(condition, stmt.Expr);
        var happened = false;
        splits = followsCanCalls
          ? WithSplitChecksFollowingCanCalls(() => TrSplitExpr(proofBuilder.Context, condition, etran, true, out happened))
          : TrSplitExpr(proofBuilder.Context, condition, etran, true, out happened);
        splitHappened = happened;
      }
      if (!splitHappened) {
        var desc = new AssertStatementDescription(stmt, errorMessage, successMessage);
        proofBuilder.Add(Assert(stmt.Origin,
          options.Get(CommonOptionBag.ConsistentObligationChecks) ? splits[0].E : etran.TrExpr(condition), desc, stmt.Origin, proofBuilder.Context,
          etran.TrAttributes(stmt.Attributes, null)));
      } else {
        foreach (var split in splits) {
          if (split.IsChecked) {
            var tok = split.E.tok;
            var desc = new AssertStatementDescription(stmt, errorMessage, successMessage);
            proofBuilder.Add(AssertAndForget(proofBuilder.Context, ToDafnyToken(tok), split.E, desc, stmt.Origin,
              etran.TrAttributes(stmt.Attributes, null))); // attributes go on every split
          }
        }
      }

      return splitHappened;
    }
  }
}