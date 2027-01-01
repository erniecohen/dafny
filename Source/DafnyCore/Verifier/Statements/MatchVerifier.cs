using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using Microsoft.Boogie;
using Microsoft.Dafny;
using VCGeneration.Splits;
using IdentifierExpr = Microsoft.Boogie.IdentifierExpr;
using Type = Microsoft.Dafny.Type;

namespace DafnyCore.Verifier.Statements;

public class MatchStmtVerifier {
  public static void TrMatchStmt(BoogieGenerator generator, MatchStmt stmt, BoogieStmtListBuilder builder, Variables locals, BoogieGenerator.ExpressionTranslator etran) {
    Contract.Requires(stmt != null);
    Contract.Requires(builder != null);
    Contract.Requires(locals != null);
    Contract.Requires(etran != null);

    var missingCases = MissingCasesForTranslation(stmt);

    generator.TrStmt_CheckWellformed(stmt.Source, builder, locals, etran, true);
    // Pattern locals assume their declared field types. A suspended source
    // must establish membership before those assumptions enter any branch.
    generator.CheckCoRecursiveValueMembership(stmt.Source, stmt.Source.Type, builder, etran);
    Expr source = etran.TrExpr(stmt.Source);
    var b = new BoogieStmtListBuilder(generator, generator.Options, builder.Context);
    b.Add(BoogieGenerator.TrAssumeCmd(stmt.Origin, Expr.False));
    StmtList els = b.Collect(stmt.Origin);
    IfCmd ifCmd = null;
    foreach (var missingCtor in missingCases) {
      // havoc all bound variables
      b = new BoogieStmtListBuilder(generator, generator.Options, builder.Context);
      var newLocals = new Variables();
      Expr r = generator.CtorInvocation(stmt.Origin, missingCtor, etran, newLocals, b);
      locals.AddRange(newLocals.Values);

      if (newLocals.Count != 0) {
        List<IdentifierExpr> havocIds = [];
        foreach (Variable local in newLocals.Values) {
          havocIds.Add(new IdentifierExpr(local.tok, local));
        }
        builder.Add(new HavocCmd(stmt.Origin, havocIds));
      }
      String missingStr = stmt.Context.FillHole(new IdCtx(missingCtor)).AbstractAllHoles()
        .ToString();
      var desc = new MatchIsComplete("statement", missingStr);
      b.Add(generator.Assert(stmt.Origin, Expr.False, desc, builder.Context));

      Expr guard = Expr.Eq(source, r);
      ifCmd = new IfCmd(stmt.Origin, guard, b.Collect(stmt.Origin), ifCmd, els);
      els = null;
    }
    for (int i = stmt.Cases.Count; 0 <= --i;) {
      var mc = stmt.Cases[i];
      generator.CurrentIdGenerator.Push();
      // havoc all bound variables
      b = new BoogieStmtListBuilder(generator, generator.Options, builder.Context);
      var newLocals = new Variables();
      Expr r = CtorInvocation(generator, mc, stmt.Source.Type, etran, locals, b,
        stmt.IsGhost ? BoogieGenerator.NOALLOC : BoogieGenerator.ISALLOC, newLocals);

      if (newLocals.Count != 0) {
        List<IdentifierExpr> havocIds = [];
        foreach (Variable local in newLocals.Values) {
          havocIds.Add(new IdentifierExpr(local.tok, local));
        }
        builder.Add(new HavocCmd(mc.Origin, havocIds));
      }

      // translate the body into b
      var prevDefiniteAssignmentTrackers = generator.DefiniteAssignmentTrackers;
      generator.TrStmtList(mc.Body, b, locals, etran);
      generator.DefiniteAssignmentTrackers = prevDefiniteAssignmentTrackers;

      Expr guard = Expr.Eq(source, r);
      ifCmd = new IfCmd(mc.Origin, guard, b.Collect(mc.Origin), ifCmd, els, BlockRewriter.AllowSplitQ);
      els = null;
      generator.CurrentIdGenerator.Pop();
    }
    if (ifCmd != null) {
      builder.Add(ifCmd);
    }
  }

  private static List<DatatypeCtor> MissingCasesForTranslation(IMatch match) {
    // A resolved match can be emitted by several translators. Complete its
    // translation view without adding metadata to the shared resolved node.
    var missingCases = ModuleNamingScope.Current == null
      ? match.MissingCases : new List<DatatypeCtor>(match.MissingCases);
    FillMissingCases(match, missingCases);
    return missingCases;
  }

  private static void FillMissingCases(IMatch match, List<DatatypeCtor> missingCases) {
    Contract.Requires(match != null);
    if (missingCases.Any()) {
      return;
    }

    var dtd = match.Source.Type.AsDatatype;
    var constructors = dtd?.ConstructorsByName;

    ISet<string> memberNamesUsed = new HashSet<string>();

    foreach (var matchCase in match.Cases) {
      if (constructors != null) {
        Contract.Assert(dtd != null);
        var ctorId = matchCase.Ctor.Name;
        if (match.Source.Type.AsDatatype is TupleTypeDecl) {
          var tuple = (TupleTypeDecl)match.Source.Type.AsDatatype;
          ctorId = SystemModuleManager.TupleTypeCtorName(tuple.Dims);
        }

        if (constructors.ContainsKey(ctorId)) {
          memberNamesUsed.Add(ctorId); // add mc.Id to the set of names used
        }
      }
    }
    if (dtd != null && memberNamesUsed.Count != dtd.Ctors.Count) {
      // We could complain about the syntactic omission of constructors:
      //   Reporter.Error(MessageSource.Resolver, stmt, "match statement does not cover all constructors");
      // but instead we let the verifier do a semantic check.
      // So, for now, record the missing constructors:
      foreach (var ctr in dtd.Ctors) {
        if (!memberNamesUsed.Contains(ctr.Name)) {
          missingCases.Add(ctr);
        }
      }
      Contract.Assert(memberNamesUsed.Count + missingCases.Count == dtd.Ctors.Count);
    }
  }

  /// <summary>
  /// The variables of the case are added to "locals" only if they are new. They already exist there if the match
  /// has been translated before in the same implementation (see AddImplementationWithAttributes). They are also
  /// collected in "caseLocals", if it is given.
  /// </summary>
  private static Expr CtorInvocation(BoogieGenerator generator, MatchCase mc, Type sourceType,
    BoogieGenerator.ExpressionTranslator etran, Variables locals, BoogieStmtListBuilder localTypeAssumptions,
    IsAllocType isAlloc, Variables caseLocals = null) {
    Contract.Requires(mc != null);
    Contract.Requires(sourceType != null);
    Contract.Requires(etran != null);
    Contract.Requires(locals != null);
    Contract.Requires(localTypeAssumptions != null);
    Contract.Ensures(Contract.Result<Expr>() != null);

    sourceType = sourceType.NormalizeExpand();
    Contract.Assert(sourceType.TypeArgs.Count == mc.Ctor.EnclosingDatatype.TypeArgs.Count);
    var subst = new Dictionary<TypeParameter, Type>();
    for (var i = 0; i < mc.Ctor.EnclosingDatatype.TypeArgs.Count; i++) {
      subst.Add(mc.Ctor.EnclosingDatatype.TypeArgs[i], sourceType.TypeArgs[i]);
    }

    List<Expr> args = [];
    for (int i = 0; i < mc.Arguments.Count; i++) {
      BoundVar p = mc.Arguments[i];
      var nm = p.AssignUniqueName(generator.CurrentDeclaration.IdGenerator);
      Variable local = locals.GetValueOrDefault(nm);  // find previous local
      if (local == null) {
        local = new Microsoft.Boogie.LocalVariable(p.Origin, new TypedIdent(p.Origin, nm, generator.TrType(p.Type)));
        locals.Add(local);
      } else {
        Contract.Assert(Equals(local.TypedIdent.Type, generator.TrType(p.Type)));
      }
      caseLocals?.Add(local);
      var pFormalType = mc.Ctor.Formals[i].Type.Subst(subst);
      var pIsAlloc = (isAlloc == BoogieGenerator.ISALLOC) ? generator.IsAllocContext.Var(p) : BoogieGenerator.NOALLOC;
      Expr wh = generator.GetWhereClause(p.Origin, new IdentifierExpr(p.Origin, local), pFormalType, etran, pIsAlloc);
      if (wh != null) {
        localTypeAssumptions.Add(BoogieGenerator.TrAssumeCmd(p.Origin, wh));
      }
      generator.CheckSubrange(p.Origin, new IdentifierExpr(p.Origin, local), pFormalType, p.Type,
        new Microsoft.Dafny.IdentifierExpr(p.Origin, p), localTypeAssumptions, etran: etran);
      args.Add(generator.CondApplyBox(mc.Origin, new IdentifierExpr(p.Origin, local), Cce.NonNull(p.Type), mc.Ctor.Formals[i].Type));
    }
    IdentifierExpr id = new IdentifierExpr(mc.Origin, mc.Ctor.FullName, generator.Predef.DatatypeType);
    return new NAryExpr(mc.Origin, new FunctionCall(id), args);
  }

  public static void TrMatchExpr(BoogieGenerator boogieGenerator, MatchExpr me, WFOptions wfOptions, Variables locals,
    BoogieStmtListBuilder builder, BoogieGenerator.ExpressionTranslator etran, BoogieGenerator.AddResultCommands addResultCommands) {
    var missingCases = MissingCasesForTranslation(me);

    boogieGenerator.CheckWellformed(me.Source, wfOptions, locals, builder, etran);
    // Establish the source's type before assuming the pattern variables' types.
    boogieGenerator.CheckCoRecursiveValueMembership(me.Source, me.Source.Type, builder, etran);
    Expr src = etran.TrExpr(me.Source);
    IfCmd ifCmd = null;
    BoogieStmtListBuilder elsBldr = new BoogieStmtListBuilder(boogieGenerator, boogieGenerator.Options, builder.Context);
    elsBldr.Add(BoogieGenerator.TrAssumeCmd(me.Origin, Expr.False));
    StmtList els = elsBldr.Collect(me.Origin);
    foreach (var missingCtor in missingCases) {
      // havoc all bound variables
      var b = new BoogieStmtListBuilder(boogieGenerator, boogieGenerator.Options, builder.Context);
      var newLocals = new Variables();
      Expr r = boogieGenerator.CtorInvocation(me.Origin, missingCtor, etran, newLocals, b);
      locals.AddRange(newLocals.Values);

      if (newLocals.Count != 0) {
        List<IdentifierExpr> havocIds = [];
        foreach (Variable local in newLocals.Values) {
          havocIds.Add(new IdentifierExpr(local.tok, local));
        }

        builder.Add(new HavocCmd(me.Origin, havocIds));
      }

      String missingStr = me.Context.FillHole(new IdCtx(missingCtor)).AbstractAllHoles().ToString();
      b.Add(boogieGenerator.Assert(boogieGenerator.GetToken(me), Expr.False,
        new MatchIsComplete("expression", missingStr), builder.Context));

      Expr guard = Expr.Eq(src, r);
      ifCmd = new IfCmd(me.Origin, guard, b.Collect(me.Origin), ifCmd, els, BlockRewriter.AllowSplitQ);
      els = null;
    }

    for (int i = me.Cases.Count; 0 <= --i;) {
      MatchCaseExpr mc = me.Cases[i];
      var b = new BoogieStmtListBuilder(boogieGenerator, boogieGenerator.Options, builder.Context);
      var caseLocals = new Variables();
      Expr ct = CtorInvocation(boogieGenerator, mc, me.Source.Type, etran, locals, b, BoogieGenerator.NOALLOC, caseLocals);
      foreach (var local in caseLocals.Values) {
        boogieGenerator.HavocInUnrolledLoops(new IdentifierExpr(local.tok, local), builder);
      }
      // generate:  if (src == ctor(args)) { assume args-is-well-typed; mc.Body is well-formed; assume Result == TrExpr(case); } else ...

      boogieGenerator.CheckWellformedWithResult(mc.Body, wfOptions, locals, b, etran, addResultCommands);
      ifCmd = new IfCmd(mc.Origin, Expr.Eq(src, ct), b.Collect(mc.Origin), ifCmd, els);
      els = null;
    }

    builder.Add(ifCmd);
  }
}