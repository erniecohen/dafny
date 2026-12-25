//-----------------------------------------------------------------------------
//
// Copyright (C) Microsoft Corporation.  All Rights Reserved.
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Reflection;
using System.Security.Cryptography;
using Bpl = Microsoft.Boogie;
using BplParser = Microsoft.Boogie.Parser;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using Microsoft.Boogie;
using static Microsoft.Dafny.Util;
using Core;
using DafnyCore.Verifier;
using Microsoft.BaseTypes;
using Microsoft.Dafny.Compilers;
using Microsoft.Dafny.Triggers;
using Action = System.Action;
using PODesc = Microsoft.Dafny.ProofObligationDescription;
using static Microsoft.Dafny.GenericErrors;

namespace Microsoft.Dafny {
  public partial class BoogieGenerator {
    /// <summary>
    /// The body of an iterator is in the verification scope with the iterator.  The body of a copy whose SCC its module
    /// changed is also in the scope with that module, when the copy comes from a refinement base outside the scope.
    /// </summary>
    bool IteratorBodyInVerificationScope(IteratorDecl iter) {
      if (InVerificationScope(iter) || AddedInvariantsInVerificationScope(iter)) {
        return true;
      }
      var module = iter.EnclosingModuleDefinition;
      // The visibility is tested first; see BodyInVerificationScope.
      return iter.IsVisibleInScope(verificationScope) && !module.IsFacade &&
             module.ShouldVerify(program.Compilation) && MustCheckInheritedTermination(iter, options);
    }

    /// <summary>
    /// The scope token of the body of "iter".  It marks the body of a copy whose SCC the current module changed, so
    /// that the pipeline verifies it.
    /// </summary>
    private CanVerifyOrigin IteratorBodyToken(IteratorDecl iter) {
      var token = GetToken(iter);
      return MustCheckInheritedTermination(iter, options)
        ? new CanVerifyOrigin(token.CanVerify) { IsReverifiedInheritedCheck = true }
        : token;
    }

    void AddIteratorSpecAndBody(IteratorDecl iter) {
      Contract.Requires(iter != null);
      Contract.Ensures(fuelContext == Contract.OldValue(fuelContext));

      FuelContext oldFuelContext = this.fuelContext;
      this.fuelContext = FuelSetting.NewFuelContext(iter);
      IsAllocContext = new IsAllocContext(options, false);

      // wellformedness check for method specification
      Bpl.Procedure proc = AddIteratorProc(iter, MethodTranslationKind.SpecWellformedness);
      sink.AddTopLevelDeclaration(proc);
      if (InVerificationScope(iter) || AddedInvariantsInVerificationScope(iter)) {
        AddIteratorWellformednessCheck(iter, proc);
      }
      // the method itself
      // The scope is checked first; see AddMethod_Top.
      if (IteratorBodyInVerificationScope(iter) && iter.Body != null) {
        proc = AddIteratorProc(iter, MethodTranslationKind.Implementation);
        sink.AddTopLevelDeclaration(proc);
        // ...and its implementation
        AddIteratorImpl(iter, proc);
      }
      this.fuelContext = oldFuelContext;
      IsAllocContext = null;
    }


    Bpl.Procedure AddIteratorProc(IteratorDecl iter, MethodTranslationKind kind) {
      Contract.Requires(iter != null);
      Contract.Requires(kind == MethodTranslationKind.SpecWellformedness || kind == MethodTranslationKind.Implementation);
      Contract.Requires(Predef != null);
      Contract.Requires(currentModule == null && codeContext == null);
      Contract.Ensures(currentModule == null && codeContext == null);
      Contract.Ensures(Contract.Result<Bpl.Procedure>() != null);

      proofDependencies.SetCurrentDefinition(MethodVerboseName(iter.FullDafnyName, kind), iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);

      var inParams = new List<Bpl.Variable>();
      GenerateMethodParametersChoose(iter.Origin, iter, kind,
        true, true, false, etran, inParams, out var outParams);

      var req = new List<Bpl.Requires>();
      var mod = new List<Bpl.IdentifierExpr>();
      var ens = new List<Bpl.Ensures>();
      // FREE PRECONDITIONS
      mod.Add(etran.HeapCastToIdentifierExpr);

      if (kind != MethodTranslationKind.SpecWellformedness) {
        // USER-DEFINED SPECIFICATIONS
        var comment = "user-defined preconditions";
        foreach (var p in iter.Requires) {
          req.Add(FreeRequires(p.E.Origin, etran.CanCallAssumptionForVerification(p.E), comment, true));
          var (errorMessage, successMessage) = CustomErrorMessage(p.Attributes);
          if (p.Label != null && kind == MethodTranslationKind.Implementation) {
            // don't include this precondition here, but record it for later use
            p.Label.E = etran.Old.TrExpr(p.E);
          } else {
            foreach (var split in TrSplitExprForMethodSpec(new BodyTranslationContext(false), p.E, etran, kind)) {
              if (kind == MethodTranslationKind.Call && split.Tok.IsInherited(currentModule)) {
                // this precondition was inherited into this module, so just ignore it
              } else {
                req.Add(Requires(split.Tok, split.IsOnlyFree, p.E, split.E, errorMessage, successMessage, comment));
                comment = null;
                // the free here is not linked to the free on the original expression (this is free things generated in the splitting.)
              }
            }
          }
        }
        comment = "user-defined postconditions";
        var ensuresEtran = etran;
        if (!options.Get(CommonOptionBag.LegacyIteratorEnsuresState)) {
          // Issue 884: MoveNext promises the "ensures" clauses, so in them "old" denotes the state in which it was
          // called. That state is in $_OldIterHeap, which is an out-parameter for the postconditions to mention it.
          var oldIterHeap = OldIterHeap(iter.Origin);
          outParams.GetOrAdd(new Bpl.Formal(iter.Origin, new Bpl.TypedIdent(iter.Origin, oldIterHeap.Name, Predef.HeapType,
            OldIterHeapWhereClause(iter.Origin, etran)), false));
          ensuresEtran = YieldEtran(iter, iter.Origin, etran);
        }
        foreach (var p in iter.Ensures) {
          var canCalls = ensuresEtran.CanCallAssumptionForVerification(p.E);
          AddEnsures(ens, FreeEnsures(p.E.Origin, canCalls, comment, true));

          foreach (var split in TrSplitExprForMethodSpec(new BodyTranslationContext(false), p.E, ensuresEtran, kind)) {
            if (kind == MethodTranslationKind.Implementation && split.Tok.IsInherited(currentModule)) {
              // this postcondition was inherited into this module, so just ignore it
            } else {
              var nonchecking = options.Get(CommonOptionBag.ConsistentObligationChecks) &&
                kind == MethodTranslationKind.Implementation && assertionOnlyFilter == null;
              var ensures = Ensures(split.Tok, split.IsOnlyFree || nonchecking, p.E, split.E, null, null, comment);
              if (options.Get(CommonOptionBag.LegacyUncheckedIteratorPostconditions)) {
                ens.Add(ensures);
              } else {
                // Issue 826: count the obligation, or AddIteratorImpl omits an implementation that has no other one.
                AddEnsures(ens, ensures);
              }
              comment = null;
            }
          }
        }
        foreach (BoilerplateTriple tri in GetTwoStateBoilerplate(iter.Origin, iter.Modifies.Expressions, false, iter.AllowsAllocation, etran.Old, etran, etran.Old)) {
          ens.Add(Ensures(tri.tok, tri.IsFree, null, tri.Expr, tri.ErrorMessage, tri.SuccessMessage, tri.Comment));
        }
      }

      var name = MethodName(iter, kind);
      var proc = new Bpl.Procedure(iter.Origin, name, [],
        inParams, outParams.Values.ToList(), false, req, mod, ens, etran.TrAttributes(iter.Attributes, null));
      AddVerboseNameAttribute(proc, iter.FullDafnyName, kind);

      currentModule = null;
      codeContext = null;

      return proc;
    }

    void AddIteratorWellformednessCheck(IteratorDecl iter, Procedure proc) {
      Contract.Requires(iter != null);
      Contract.Requires(proc != null);
      Contract.Requires(currentModule == null && codeContext == null);
      Contract.Ensures(currentModule == null && codeContext == null);

      proofDependencies.SetCurrentDefinition(proc.VerboseName, iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      List<Variable> inParams = Bpl.Formal.StripWhereClauses(proc.InParams);
      Contract.Assert(1 <= inParams.Count);  // there should at least be a receiver parameter
      Contract.Assert(proc.OutParams.Count == 0);

      var builder = new BoogieStmtListBuilder(this, options, new BodyTranslationContext(false));
      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);
      // Don't do reads checks since iterator reads clauses mean something else.
      // See comment inside GenerateIteratorImplPrelude().
      etran = etran.WithReadsFrame(null);
      var localVariables = new Variables();
      GenerateIteratorImplPrelude(iter, inParams, [], builder, localVariables, etran);

      // check well-formedness of any default-value expressions (before assuming preconditions)
      CheckDefaultValues(iter.Ins, builder, formal => InParameterTypeAssumption(formal, etran), formal => {
        var e = formal.DefaultValue;
        CheckWellformed(e, new WFOptions(null, false, false, true), localVariables, builder, etran.WithReadsFrame(etran.readsFrame, null));
        builder.Add(new Bpl.AssumeCmd(e.Origin, etran.CanCallAssumptionForVerification(e)));
        CheckSubrange(e.Origin, etran.TrExpr(e), e.Type, formal.Type, e, builder, etran: etran);
      });
      // check well-formedness of the preconditions, and then assume each one of them
      var wfOptions = new WFOptions();
      foreach (var p in iter.Requires) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, builder, etran, "iterator requires clause");
      }
      // check well-formedness of the modifies and reads clauses
      CheckFrameWellFormed(wfOptions, iter.Modifies.Expressions, localVariables, builder, etran);
      CheckFrameWellFormed(wfOptions, iter.Reads.Expressions, localVariables, builder, etran);
      // check well-formedness of the decreases clauses
      foreach (var p in iter.Decreases.Expressions) {
        CheckWellformed(p, wfOptions, localVariables, builder, etran);
      }

      // Next, we assume about this.* whatever we said that the iterator constructor promises
      foreach (var p in ConjunctsOf(iter.Member_Init.Ens)) {
        builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator ensures clause"));
      }

      // play havoc with the heap, except at the locations prescribed by (this._reads - this._modifies - {this})
      var th = new ThisExpr(iter);  // resolve here
      var rds = new MemberSelectExpr(iter.Origin, th, iter.Member_Reads);
      var mod = new MemberSelectExpr(iter.Origin, th, iter.Member_Modifies);
      builder.Add(Call(builder.Context, iter.Origin, "$IterHavoc0",
        [etran.TrExpr(th), etran.TrExpr(rds), etran.TrExpr(mod)],
        []));

      // assume the automatic yield-requires precondition (which is always well-formed):  this.Valid()
      var validCall = new FunctionCallExpr(iter.Origin, new Name("Valid"), th, iter.Origin, Token.NoToken, new List<Expression>());
      validCall.Function = iter.Member_Valid;  // resolve here
      validCall.Type = Type.Bool;  // resolve here
      validCall.TypeApplication_AtEnclosingClass = iter.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp));  // resolve here
      validCall.TypeApplication_JustFunction = []; // resolved here

      builder.Add(TrAssumeCmd(iter.Origin, etran.TrExpr(validCall)));

      // check well-formedness of the user-defined part of the yield-requires
      foreach (var p in iter.YieldRequires) {
        CheckWellformedAndAssume(p.E, new WFOptions(), localVariables, builder, etran, "iterator yield-requires clause");
      }

      // save the heap (representing the state where yield-requires holds):  $_OldIterHeap := Heap;
      var oldIterHeap = localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin, new Bpl.TypedIdent(iter.Origin, "$_OldIterHeap", Predef.HeapType)));
      builder.Add(Bpl.Cmd.SimpleAssign(iter.Origin, new Bpl.IdentifierExpr(iter.Origin, oldIterHeap), etran.HeapExpr));
      // simulate a modifies this, this._modifies, this._new;
      var nw = new MemberSelectExpr(iter.Origin, th, iter.Member_New);
      builder.Add(Call(builder.Context, iter.Origin, "$IterHavoc1",
        [etran.TrExpr(th), etran.TrExpr(mod), etran.TrExpr(nw)],
        []));
      // assume the implicit postconditions promised by MoveNext:
      // assume fresh(_new - old(_new));
      var yeEtran = new ExpressionTranslator(this, Predef, etran.HeapExpr, new Bpl.IdentifierExpr(iter.Origin, "$_OldIterHeap", Predef.HeapType), iter);
      var old_nw = new OldExpr(iter.Origin, nw);
      old_nw.Type = nw.Type;  // resolve here
      var setDiff = new BinaryExpr(iter.Origin, BinaryExpr.Opcode.Sub, nw, old_nw);
      setDiff.ResolvedOp = BinaryExpr.ResolvedOpcode.SetDifference; setDiff.Type = nw.Type;  // resolve here
      Expression cond = new FreshExpr(iter.Origin, setDiff);
      cond.Type = Type.Bool;  // resolve here
      builder.Add(TrAssumeCmd(iter.Origin, yeEtran.TrExpr(cond)));

      // check wellformedness of postconditions
      var yeBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      var endBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      // In the yield-ensures case:  assume this.Valid();
      yeBuilder.Add(TrAssumeCmdWithDependencies(yeEtran, iter.Origin, validCall, "iterator validity"));
      Contract.Assert(iter.OutsFields.Count == iter.OutsHistoryFields.Count);
      for (int i = 0; i < iter.OutsFields.Count; i++) {
        var y = iter.OutsFields[i];
        var ys = iter.OutsHistoryFields[i];
        var thisY = new MemberSelectExpr(iter.Origin, th, y);
        var thisYs = new MemberSelectExpr(iter.Origin, th, ys);
        var oldThisYs = new OldExpr(iter.Origin, thisYs);
        oldThisYs.Type = thisYs.Type;  // resolve here
        var singleton = new SeqDisplayExpr(iter.Origin, [thisY]);
        singleton.Type = thisYs.Type;  // resolve here
        var concat = new BinaryExpr(iter.Origin, BinaryExpr.Opcode.Add, oldThisYs, singleton);
        concat.ResolvedOp = BinaryExpr.ResolvedOpcode.Concat; concat.Type = oldThisYs.Type;  // resolve here

        // In the yield-ensures case:  assume this.ys == old(this.ys) + [this.y];
        yeBuilder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(yeEtran.TrExpr(thisYs), yeEtran.TrExpr(concat))));
        // In the ensures case:  assume this.ys == old(this.ys);
        endBuilder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(yeEtran.TrExpr(thisYs), yeEtran.TrExpr(oldThisYs))));
      }

      foreach (var p in iter.YieldEnsures) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, yeBuilder, yeEtran, "iterator yield-ensures clause");
      }
      foreach (var p in iter.Ensures) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, endBuilder, yeEtran, "iterator ensures clause");
      }
      builder.Add(new Bpl.IfCmd(iter.Origin, null, yeBuilder.Collect(iter.Origin), null, endBuilder.Collect(iter.Origin)));

      Bpl.StmtList stmts = builder.Collect(iter.Origin);

      if (EmitImplementation(iter.Attributes)) {
        QKeyValue kv = etran.TrAttributes(iter.Attributes, null);
        AddImplementationWithAttributes(GetToken(iter), proc, inParams, [],
          localVariables, stmts, kv);
      }

      Reset();
    }

    void AddIteratorImpl(IteratorDecl iter, Bpl.Procedure proc) {
      Contract.Requires(iter != null);
      Contract.Requires(proc != null);
      Contract.Requires(sink != null && Predef != null);
      Contract.Requires(iter.Body != null);
      Contract.Requires(currentModule == null && codeContext == null && yieldCountVariable == null && _tmpIEs.Count == 0);
      Contract.Ensures(currentModule == null && codeContext == null && yieldCountVariable == null && _tmpIEs.Count == 0);

      proofDependencies.SetCurrentDefinition(proc.VerboseName, iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      List<Variable> inParams = Bpl.Formal.StripWhereClauses(proc.InParams);
      Contract.Assert(1 <= inParams.Count);  // there should at least be a receiver parameter
      var outParams = Bpl.Formal.StripWhereClauses(proc.OutParams);

      var builder = new BoogieStmtListBuilder(this, options, new BodyTranslationContext(iter.ContainsHide));
      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);
      // Don't do reads checks since iterator reads clauses mean something else.
      // See comment inside GenerateIteratorImplPrelude().
      etran = etran.WithReadsFrame(null);
      var localVariables = new Variables();
      GenerateIteratorImplPrelude(iter, inParams, [], builder, localVariables, etran);

      // add locals for the yield-history variables and the extra variables
      // Assume the precondition and postconditions of the iterator constructor method
      foreach (var p in ConjunctsOf(iter.Member_Init.Req)) {
        if (p.Label != null) {
          // don't include this precondition here
          Contract.Assert(p.Label.E != null);  // it should already have been recorded
        } else {
          builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator constructor requires clause"));
        }
      }
      foreach (var p in ConjunctsOf(iter.Member_Init.Ens)) {
        // these postconditions are two-state predicates, but that's okay, because we haven't changed anything yet
        builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator constructor ensures clause"));
      }
      // add the _yieldCount variable, and assume its initial value to be 0
      yieldCountVariable = (Bpl.LocalVariable)localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin,
        new Bpl.TypedIdent(iter.Origin, iter.YieldCountVariable.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(iter.YieldCountVariable.Type))));
      yieldCountVariable.TypedIdent.WhereExpr = YieldCountAssumption(iter, etran);  // by doing this after setting "yieldCountVariable", the variable can be used by YieldCountAssumption
      builder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(new Bpl.IdentifierExpr(iter.Origin, yieldCountVariable), Bpl.Expr.Literal(0))));
      if (outParams.Count == 0) {
        // add a variable $_OldIterHeap
        localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin, new Bpl.TypedIdent(iter.Origin,
          OldIterHeap(iter.Origin).Name, Predef.HeapType, OldIterHeapWhereClause(iter.Origin, etran))));
      }

      // do an initial YieldHavoc
      YieldHavoc(iter.Origin, iter, builder, etran);

      // translate the body of the iterator
      Bpl.StmtList stmts;
      if (options.Get(CommonOptionBag.ConsistentObligationChecks)) {
        TrStmtList([iter.Body], builder, localVariables, etran, null, processLabels: false);
        CheckIteratorPostconditions(iter, iter.Origin, builder, localVariables, etran);
        stmts = builder.Collect(iter.Body.StartToken);
      } else {
        stmts = TrStmt2StmtList(builder, iter.Body, localVariables, etran);
      }

      if (EmitImplementation(iter.Attributes)) {
        // emit the impl only when there are proof obligations.
        QKeyValue kv = etran.TrAttributes(iter.Attributes, null);

        AddImplementationWithAttributes(IteratorBodyToken(iter), proc, inParams,
          outParams, localVariables, stmts, kv);
      }

      yieldCountVariable = null;
      Reset();
    }

    private Bpl.IdentifierExpr OldIterHeap(IOrigin tok) => new(tok, "$_OldIterHeap", Predef.HeapType);

    private Bpl.Expr OldIterHeapWhereClause(IOrigin tok, ExpressionTranslator etran) {
      return BplAnd(
        FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, OldIterHeap(tok)),
        HeapSucc(OldIterHeap(tok), etran.HeapExpr));
    }

    /// <summary>
    /// A translator for the postconditions of MoveNext in an iterator body: "old" denotes the state in which MoveNext was
    /// called, which is the state after the last yield, or after the initial YieldHavoc.
    /// </summary>
    ExpressionTranslator YieldEtran(IteratorDecl iter, IOrigin tok, ExpressionTranslator etran) =>
      new(this, Predef, etran.HeapExpr, OldIterHeap(tok), iter);

    private void CheckIteratorPostconditions(IteratorDecl iter, IOrigin exitOrigin, BoogieStmtListBuilder builder,
      Variables locals, ExpressionTranslator etran) {
      if (!options.Get(CommonOptionBag.LegacyIteratorEnsuresState)) {
        etran = etran.WithVerificationOldHeap(OldIterHeap(exitOrigin));
      }
      CheckExitPostconditions(iter.Ensures, exitOrigin, builder, locals, etran, false);
    }

    Bpl.Expr YieldCountAssumption(IteratorDecl iter, ExpressionTranslator etran) {
      Contract.Requires(iter != null);
      Contract.Requires(etran != null);
      Contract.Requires(yieldCountVariable != null);
      Bpl.Expr wh = Bpl.Expr.True;
      foreach (var ys in iter.OutsHistoryFields) {
        // add the conjunct:  _yieldCount == |this.ys|
        wh = BplAnd(wh, Bpl.Expr.Eq(new Bpl.IdentifierExpr(iter.Origin, yieldCountVariable),
          FunctionCall(iter.Origin, BuiltinFunction.SeqLength, null,
            ApplyUnbox(iter.Origin, ReadHeap(iter.Origin, etran.HeapExpr,
              new Bpl.IdentifierExpr(iter.Origin, etran.This, Predef.RefType),
              new Bpl.IdentifierExpr(iter.Origin, GetField(ys))), TrType(ys.Type)))));
      }
      return wh;
    }

    void GenerateIteratorImplPrelude(IteratorDecl iter, List<Variable> inParams, List<Variable> outParams,
      BoogieStmtListBuilder builder, Variables localVariables, ExpressionTranslator etran) {
      Contract.Requires(iter != null);
      Contract.Requires(inParams != null);
      Contract.Requires(outParams != null);
      Contract.Requires(builder != null);
      Contract.Requires(localVariables != null);
      Contract.Requires(Predef != null);

      // set up the information used to verify the method's modifies clause
      var iteratorFrame = new List<FrameExpression>();
      var th = new ThisExpr(iter);
      iteratorFrame.Add(new FrameExpression(iter.Origin, th, null));
      iteratorFrame.AddRange(iter.Modifies.Expressions);
      // Note we explicitly do NOT use iter.Reads, because reads clauses on iterators
      // mean something different from reads clauses on functions or methods:
      // the memory locations that are not havoced by a yield statement.
      // Look for the references to the YieldHavoc, IterHavoc0 and IterHavoc1 DafnyPrelude.bpl functions for details.
      Contract.Assert(etran.readsFrame == null);
      DefineFrame(iter.Origin, etran.ModifiesFrame(iter.Origin), iteratorFrame, builder, localVariables, null);
      builder.AddCaptureState(iter.Origin, false, "initial state");
    }

    /// <summary>
    /// Generate:
    ///   havoc Heap \ {this} \ _reads \ _new;
    ///   assume this.Valid();
    ///   assume YieldRequires;
    ///   $_OldIterHeap := Heap;
    /// </summary>
    void YieldHavoc(IOrigin tok, IteratorDecl iter, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      Contract.Requires(tok != null);
      Contract.Requires(iter != null);
      Contract.Requires(builder != null);
      Contract.Requires(etran != null);
      // havoc Heap \ {this} \ _reads \ _new;
      var th = new ThisExpr(iter);
      var rds = new MemberSelectExpr(tok, th, iter.Member_Reads);
      var nw = new MemberSelectExpr(tok, th, iter.Member_New);
      builder.Add(Call(builder.Context, tok, "$YieldHavoc",
        [etran.TrExpr(th), etran.TrExpr(rds), etran.TrExpr(nw)],
        []));
      // assume YieldRequires;
      foreach (var p in iter.YieldRequires) {
        builder.Add(TrAssumeCmdWithDependencies(etran, tok, p.E, "iterator yield-requires clause"));
      }
      // $_OldIterHeap := Heap;
      builder.Add(Bpl.Cmd.SimpleAssign(tok, new Bpl.IdentifierExpr(tok, "$_OldIterHeap", Predef.HeapType), etran.HeapExpr));
    }

    /// <summary>
    /// An iterator body changes some heap locations without a check against the enclosing modifies clause: allocation
    /// adds to this._new, and a yield adds to the yield-history fields and lets the caller change every object other
    /// than "this" and those in this._reads and this._new. A frame condition assumed after a loop or an opaque block
    /// must allow for these changes (https://github.com/erniecohen/dafny/issues/865).
    /// Returns null if "statement" makes no such change. Otherwise, returns a function that says whether the location
    /// (o, f), allocated before "statement", may be changed so. A null "f" stands for any field of "o".
    ///
    /// "etran" denotes the state after "statement" (or, for a loop, at the loop head), and it is the value of _new in
    /// that state that is used. Since _new grows only by objects that are being allocated, a previously allocated object
    /// that is in _new now has been there throughout, so every yield has preserved it.
    /// </summary>
    Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> UncheckedIteratorChanges(Statement statement, ExpressionTranslator etran) {
      if (codeContext is not IteratorDecl iter || options.Get(CommonOptionBag.LegacyYieldFrames)) {
        return null;
      }
      var yields = ContainsYield(statement);
      if (!yields && !MayAllocate(statement)) {
        return null;
      }

      var tok = statement.Origin;
      var th = new ThisExpr(iter);
      var updatedFields = new List<Field> { iter.Member_New };
      if (yields) {
        updatedFields.AddRange(iter.OutsHistoryFields);
      }
      return (o, f) => {
        var isThis = Bpl.Expr.Eq(o, etran.TrExpr(th));
        var changed = f == null ? isThis : BplAnd(isThis,
          updatedFields.Select(field => (Bpl.Expr)Bpl.Expr.Eq(f, new Bpl.IdentifierExpr(tok, GetField(field)))).Aggregate(BplOr));
        if (yields) {
          Bpl.Expr In(Field set) => FunctionCall(tok, BuiltinFunction.SetIsMember, null,
            etran.TrExpr(new MemberSelectExpr(tok, th, set)), ApplyBox(tok, o));
          var preserved = BplOr(isThis, BplOr(In(iter.Member_Reads), In(iter.Member_New)));
          changed = BplOr(changed, Bpl.Expr.Not(preserved));
        }
        return changed;
      };
    }

    /// <summary>
    /// What is still known about this._new if "statement" makes changes described by UncheckedIteratorChanges:
    /// unless _new is in the frame, nothing was removed from it, and what was added is a newly allocated object.
    /// </summary>
    Bpl.Expr IteratorNewSetGrows(IOrigin tok, IteratorDecl iter, Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> inFrame,
      ExpressionTranslator etranPre, ExpressionTranslator etran) {
      var th = new ThisExpr(iter);
      var nw = new MemberSelectExpr(tok, th, iter.Member_New);
      var oVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$o", Predef.RefType));
      var o = new Bpl.IdentifierExpr(tok, oVar);
      var before = FunctionCall(tok, BuiltinFunction.SetIsMember, null, etranPre.TrExpr(nw), ApplyBox(tok, o));
      var after = FunctionCall(tok, BuiltinFunction.SetIsMember, null, etran.TrExpr(nw), ApplyBox(tok, o));
      var trigger = new Bpl.Trigger(tok, true, [after], new Bpl.Trigger(tok, true, [before]));
      var newlyAllocated = BplAnd(Bpl.Expr.Neq(o, Predef.Null), Bpl.Expr.Not(etranPre.IsAlloced(tok, o)));
      var body = BplAnd(BplImp(before, after), BplImp(after, BplOr(before, newlyAllocated)));
      return BplOr(inFrame(etran.TrExpr(th), new Bpl.IdentifierExpr(tok, GetField(iter.Member_New))),
        new Bpl.ForallExpr(tok, [], [oVar], null, trigger, body));
    }

    /// <summary>
    /// The Boogie variables, other than the heap, that a yield in "statement" updates.
    /// </summary>
    public IEnumerable<Bpl.IdentifierExpr> VariablesUpdatedByYield(Statement statement) {
      if (codeContext is not IteratorDecl || options.Get(CommonOptionBag.LegacyYieldFrames) || !ContainsYield(statement)) {
        return [];
      }
      return [
        new Bpl.IdentifierExpr(statement.Origin, yieldCountVariable),
        new Bpl.IdentifierExpr(statement.Origin, "$_OldIterHeap", Predef.HeapType)
      ];
    }

    static bool ContainsYield(Statement statement) => statement.DescendantsAndSelf.OfType<YieldStmt>().Any();

    static bool MayAllocate(Statement statement) {
      return statement.DescendantsAndSelf.Any(s =>
        s is SingleAssignStmt { Rhs: TypeRhs } || s is CallStmt { Method.AllowsAllocation: true });
    }
  }
}
