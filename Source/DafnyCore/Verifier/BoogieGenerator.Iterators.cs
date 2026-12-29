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
        if (!options.Get(CommonOptionBag.LegacyFinishedIteratorValidity)) {
          // Issue 1092: see FinishIterator
          var finishedIterHeap = FinishedIterHeap(iter.Origin);
          outParams.GetOrAdd(new Bpl.Formal(iter.Origin,
            new Bpl.TypedIdent(iter.Origin, finishedIterHeap.Name, Predef.HeapType), false));
        }
        foreach (var p in iter.Ensures) {
          var clauseEtran = IteratorEnsuresEtran(iter, p.E, ensuresEtran);
          var canCalls = clauseEtran.CanCallAssumptionForVerification(p.E);
          AddEnsures(ens, FreeEnsures(p.E.Origin, canCalls, comment, true));

          foreach (var split in TrSplitExprForMethodSpec(new BodyTranslationContext(false), p.E, clauseEtran, kind)) {
            if (kind == MethodTranslationKind.Implementation && split.Tok.IsInherited(currentModule) && !MustReverifyInheritedCode) {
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
      if (!options.Get(CommonOptionBag.LegacyIteratorNewSet)) {
        // assume this !in this._modifies;
        // The constructor evaluates the modifies clause before it allocates "this", and the clause cannot mention "this".
        // Without this fact, a call that may modify a set of objects from the clause might change _new.
        var thisExpr = new ThisExpr(iter);
        builder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Not(FunctionCall(iter.Origin, BuiltinFunction.SetIsMember, null,
          etran.TrExpr(new MemberSelectExpr(iter.Origin, thisExpr, iter.Member_Modifies)),
          ApplyBox(iter.Origin, etran.TrExpr(thisExpr))))));
      }
      // add the _yieldCount variable, and assume its initial value to be 0
      yieldCountVariable = (Bpl.LocalVariable)localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin,
        new Bpl.TypedIdent(iter.Origin, iter.YieldCountVariable.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(iter.YieldCountVariable.Type))));
      yieldCountVariable.TypedIdent.WhereExpr = YieldCountAssumption(iter, etran);  // by doing this after setting "yieldCountVariable", the variable can be used by YieldCountAssumption
      builder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(new Bpl.IdentifierExpr(iter.Origin, yieldCountVariable), Bpl.Expr.Literal(0))));
      if (options.Get(CommonOptionBag.LegacyIteratorEnsuresState)) {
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
        FinishIterator(iter, iter.Origin, builder, localVariables, etran);
        CheckIteratorPostconditions(iter, iter.Origin, builder, localVariables, etran);
        stmts = builder.Collect(iter.Body.StartToken);
      } else {
        TrStmtList([iter.Body], builder, localVariables, etran, null, processLabels: false);
        FinishIterator(iter, iter.Origin, builder, localVariables, etran);
        stmts = builder.Collect(iter.Body.StartToken);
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

    private Bpl.IdentifierExpr FinishedIterHeap(IOrigin tok) => new(tok, "$_FinishedIterHeap", Predef.HeapType);

    /// <summary>
    /// Generate, at the end of the body of an iterator, before its postconditions are checked:
    ///   $_FinishedIterHeap := update($Heap, this, _finished, $Box($IteratorFinished));  // an arbitrary value
    ///   assume $IsGoodHeap($_FinishedIterHeap);
    /// Issue 1092: MoveNext must not be called on a finished iterator, but its caller may assume the "ensures" clauses, so
    /// these must not say that the iterator is still Valid(). Valid() has no definition and reads all fields of "this".
    /// Think of it as implying !this._finished, and of MoveNext as setting this._finished when it returns false. What is
    /// proved for an arbitrary value of the field holds for that one. No program can name the field, so only a clause that
    /// says something about the validity of "this" can depend on it.
    /// </summary>
    private void FinishIterator(IteratorDecl iter, IOrigin tok, BoogieStmtListBuilder builder,
      Variables locals, ExpressionTranslator etran) {
      if (options.Get(CommonOptionBag.LegacyFinishedIteratorValidity)) {
        return;
      }
      // The field is not a member of the class, so nothing else declares it. Without the declaration, the axiom that tells it
      // from other fields would be pruned.
      var declared = fields.ContainsKey(iter.FinishedField);
      var field = GetField(iter.FinishedField);
      if (!declared) {
        sink.AddTopLevelDeclaration(field);
      }
      // Nothing is ever assigned to or assumed of this variable, so its value is arbitrary.
      var finished = locals.GetOrAdd(new Bpl.LocalVariable(iter.Origin,
        new Bpl.TypedIdent(iter.Origin, "$IteratorFinished", Bpl.Type.Bool)));
      builder.Add(Bpl.Cmd.SimpleAssign(tok, FinishedIterHeap(tok),
        UpdateHeap(tok, etran.HeapExpr, new Bpl.IdentifierExpr(tok, etran.This, Predef.RefType),
          new Bpl.IdentifierExpr(tok, field),
          ApplyBox(tok, new Bpl.IdentifierExpr(tok, finished)))));
      builder.Add(TrAssumeCmd(tok, FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, FinishedIterHeap(tok))));
    }

    /// <summary>
    /// The translator for a postcondition of an iterator, given the one for the final state of the body. A clause that may
    /// depend on the validity of an iterator is evaluated in the state of FinishIterator. Any other clause has the same
    /// value in both states. It is evaluated in the final state, because the verifier often can't show that the value is
    /// the same: a frame axiom doesn't say so of a function that may read "this", for example by way of a set of objects.
    /// </summary>
    private ExpressionTranslator IteratorEnsuresEtran(IteratorDecl iter, Expression clause, ExpressionTranslator etran) {
      if (options.Get(CommonOptionBag.LegacyFinishedIteratorValidity) || !MayDependOnIteratorValidity(clause)) {
        return etran;
      }
      return new ExpressionTranslator(etran, FinishedIterHeap(iter.Origin)).WithOld(etran.Old);
    }

    /// <summary>
    /// Returns false only if the value of "expression" is determined by the parts of the state that a program can name.
    /// All other state is what a function without a body may read, such as Valid() of an iterator. So the result is true if
    /// the expression or the body of a function it uses, directly or indirectly, uses such a function, applies a function
    /// value (which may be such a function), or compares all fields of an object. Bodies are used even if they are opaque
    /// or not exported: they determine the value, whether or not the verifier may use them.
    /// </summary>
    private static bool MayDependOnIteratorValidity(Expression expression) {
      var visited = new HashSet<Function>();
      var todo = new Stack<Expression>();
      todo.Push(expression);
      while (todo.TryPop(out var root)) {
        foreach (var e in root.DescendantsAndSelf) {
          Function function;
          switch (e) {
            case ApplyExpr or UnchangedExpr or StmtExpr or ConcreteSyntaxExpression { ResolvedExpression: null }:
              return true;
            case SeqConstructionExpr { Initializer: var initializer } when initializer.Resolved is not LambdaExpr:
              return true;
            case FunctionCallExpr call:
              function = call.Function;
              break;
            case MemberSelectExpr { Member: Function member }:
              function = member;
              break;
            default:
              continue;
          }
          if (function.EnclosingClass is not ArrowTypeDecl && !function.ReadsHeap) {
            continue; // the state is not an argument of the function
          }
          if (function.Body == null) {
            return true;
          }
          if (visited.Add(function)) {
            todo.Push(function.Body);
          }
        }
      }
      return false;
    }

    private void CheckIteratorPostconditions(IteratorDecl iter, IOrigin exitOrigin, BoogieStmtListBuilder builder,
      Variables locals, ExpressionTranslator etran) {
      if (!options.Get(CommonOptionBag.LegacyIteratorEnsuresState)) {
        etran = etran.WithVerificationOldHeap(OldIterHeap(exitOrigin));
      }
      CheckExitPostconditions(iter.Ensures, exitOrigin, builder, locals, etran, false,
        clause => IteratorEnsuresEtran(iter, clause, etran));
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
    /// For a loop, this holds even if _new is in the frame (as it is without a modifies clause) when no part of the loop
    /// may do anything else to _new. An opaque block with _new in its frame must say in its ensures clause what is known.
    /// </summary>
    Bpl.Expr IteratorNewSetGrows(Statement statement, IteratorDecl iter, Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> inFrame,
      ExpressionTranslator etranPre, ExpressionTranslator etran) {
      var tok = statement.Origin;
      var th = new ThisExpr(iter);
      var nw = new MemberSelectExpr(tok, th, iter.Member_New);
      var oVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$o", Predef.RefType));
      var o = new Bpl.IdentifierExpr(tok, oVar);
      var before = FunctionCall(tok, BuiltinFunction.SetIsMember, null, etranPre.TrExpr(nw), ApplyBox(tok, o));
      var after = FunctionCall(tok, BuiltinFunction.SetIsMember, null, etran.TrExpr(nw), ApplyBox(tok, o));
      var trigger = new Bpl.Trigger(tok, true, [after], new Bpl.Trigger(tok, true, [before]));
      var newlyAllocated = BplAnd(Bpl.Expr.Neq(o, Predef.Null), Bpl.Expr.Not(etranPre.IsAlloced(tok, o)));
      var body = BplAnd(BplImp(before, after), BplImp(after, BplOr(before, newlyAllocated)));
      var grows = new Bpl.ForallExpr(tok, [], [oVar], null, trigger, body);
      if (statement is LoopStmt && !options.Get(CommonOptionBag.LegacyIteratorNewSet) && !MayUpdateNewSet(statement)) {
        return grows;
      }
      return BplOr(inFrame(etran.TrExpr(th), new Bpl.IdentifierExpr(tok, GetField(iter.Member_New))), grows);
    }

    /// <summary>
    /// Whether "loop" may change this._new other than by allocating objects. To be on the safe side, an assignment
    /// to the _new field of any iterator counts, and so does every modifies clause that might contain an iterator.
    /// </summary>
    static bool MayUpdateNewSet(Statement loop) {
      bool IsNewSet(Expression lhs) => lhs.Resolved is MemberSelectExpr { Member: SpecialField { SpecialId: SpecialField.ID.New } };

      bool MayContainIterator(Type type) {
        type = type.NormalizeExpand();
        if (type.AsCollectionType is { } collectionType) {
          return collectionType.TypeArgs.Any(MayContainIterator);
        }
        // An iterator is a class, so an object whose type is an ordinary class cannot be an iterator.
        return !(type is UserDefinedType { ResolvedClass: var decl } &&
                 (decl is NonNullTypeDecl nonNull ? nonNull.Class : decl) is ClassLikeDecl and not (TraitDecl or IteratorDecl));
      }

      return loop.DescendantsAndSelf.Any(s => s switch {
        SingleAssignStmt assign => IsNewSet(assign.Lhs),
        AssignSuchThatStmt suchThat => suchThat.Lhss.Any(IsNewSet),
        CallStmt call => call.Lhs.Any(IsNewSet) ||
                         call.Method.Mod.Expressions.Any(fe => !(call.Method is Constructor && fe.E is ThisExpr) && MayContainIterator(fe.E.Type)),
        ModifyStmt { Body: null } modify => modify.Mod.Expressions.Any(fe => MayContainIterator(fe.E.Type)),
        OneBodyLoopStmt { Body: null } => true,
        _ => false
      });
    }

    /// <summary>
    /// The two checks below make an iterator body respect the modifies clause of MoveNext, which includes the value that
    /// _new has when MoveNext is called. That is the state in $_OldIterHeap. The modifies frame of the body does not do
    /// this: it allows every object allocated since the iterator was created, among them an object that the body has
    /// removed from _new in an earlier call of MoveNext (https://github.com/erniecohen/dafny/issues/889).
    ///
    /// CheckIteratorNewSetGrowth makes sure that an object that was allocated in $_OldIterHeap does not get into _new.
    /// Then, such an object that is in _new now was there when MoveNext was called, so CheckIteratorWrite can use the
    /// current value of _new. Nothing about $_OldIterHeap needs to be known at the head of a loop that yields.
    ///
    /// Since these checks concern the whole body, they are also made for code inherited from a refined module.
    /// </summary>
    bool ChecksIteratorNewSet(out IteratorDecl iter) {
      iter = codeContext as IteratorDecl;
      return iter != null && yieldCountVariable != null && !options.Get(CommonOptionBag.LegacyIteratorNewSet);
    }

    static Bpl.Expr InIteratorNewSet(BoogieGenerator generator, IOrigin tok, IteratorDecl iter, Bpl.Expr o, Bpl.Expr heap) {
      var set = generator.ApplyUnbox(tok, generator.ReadHeap(tok, heap, new Bpl.IdentifierExpr(tok, "this", generator.Predef.RefType),
        new Bpl.IdentifierExpr(tok, generator.GetField(iter.Member_New))), generator.Predef.SetType);
      return generator.FunctionCall(tok, BuiltinFunction.SetIsMember, null, set, generator.ApplyBox(tok, o));
    }

    /// <summary>
    /// "o" was allocated when the iterator was created, or is in _new, or has been allocated by this call of MoveNext.
    /// </summary>
    Bpl.Expr IteratorMayWrite(IOrigin tok, IteratorDecl iter, Bpl.Expr o, ExpressionTranslator etran) {
      return BplOr(etran.Old.IsAlloced(tok, o),
        BplOr(InIteratorNewSet(this, tok, iter, o, etran.HeapExpr),
          Bpl.Expr.Not(new ExpressionTranslator(this, Predef, OldIterHeap(tok), iter).IsAlloced(tok, o))));
    }

    /// <summary>
    /// Check an assignment to a field or an array element of "obj".
    /// </summary>
    void CheckIteratorWrite(IOrigin tok, Expression dafnyObj, Bpl.Expr obj, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      if (ChecksIteratorNewSet(out var iter) && dafnyObj is not ThisExpr) {
        builder.Add(Assert(new ForceCheckOrigin(tok), IteratorMayWrite(tok, iter, obj, etran),
          new IteratorWriteAllowed("assignment"), builder.Context));
      }
    }

    /// <summary>
    /// Check the modifies clause of a call or a "modify" statement without a body. No such check is needed for a loop or
    /// a block with a modifies clause, because every change that its body makes is checked.
    /// </summary>
    void CheckIteratorWrites(IOrigin tok, string whatKind, List<FrameExpression> frame, Expression receiverReplacement,
      Dictionary<IVariable, Expression> substMap, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      if (!ChecksIteratorNewSet(out var iter) || frame.Count == 0) {
        return;
      }
      var oVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$o", Predef.RefType));
      var o = new Bpl.IdentifierExpr(tok, oVar);
      var fVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$f", Predef.FieldName(tok)));
      var f = new Bpl.IdentifierExpr(tok, fVar);
      var ante = BplAnd(BplAnd(Bpl.Expr.Neq(o, Predef.Null), etran.IsAlloced(tok, o)),
        InRWClause(tok, o, f, frame, etran, receiverReplacement, substMap));
      builder.Add(Assert(new ForceCheckOrigin(tok),
        new Bpl.ForallExpr(tok, [], [oVar, fVar], BplImp(ante, IteratorMayWrite(tok, iter, o, etran))),
        new IteratorWriteAllowed(whatKind), builder.Context));
    }

    /// <summary>
    /// Check that every object that is in _new in the current heap, but not in "previousHeap", has been allocated by this
    /// call of MoveNext. To be used after a change of the heap that is known only by its modifies clause, "frame"; an
    /// assignment to _new is allowed only to shrink the set.
    /// </summary>
    void CheckIteratorNewSetGrowth(IOrigin tok, string whatKind, List<FrameExpression> frame, Bpl.Expr previousHeap,
      BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      if (!ChecksIteratorNewSet(out var iter) || frame.Count == 0) {
        return;
      }
      var oVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$o", Predef.RefType));
      var o = new Bpl.IdentifierExpr(tok, oVar);
      var after = InIteratorNewSet(this, tok, iter, o, etran.HeapExpr);
      var body = BplImp(after, BplOr(InIteratorNewSet(this, tok, iter, o, previousHeap),
        Bpl.Expr.Not(new ExpressionTranslator(this, Predef, OldIterHeap(tok), iter).IsAlloced(tok, o))));
      builder.Add(Assert(new ForceCheckOrigin(tok),
        new Bpl.ForallExpr(tok, [], [oVar], null, new Bpl.Trigger(tok, true, [after]), body),
        new IteratorNewSetGrowth(whatKind), builder.Context));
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
