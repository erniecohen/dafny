using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using DafnyCore.Verifier;
using Microsoft.Boogie;
using Bpl = Microsoft.Boogie;
using BplParser = Microsoft.Boogie.Parser;
using static Microsoft.Dafny.Util;
using Action = System.Action;
using PODesc = Microsoft.Dafny.ProofObligationDescription;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {

  void TrCallStmt(CallStmt s, BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran, Bpl.IdentifierExpr actualReceiver) {
    Contract.Requires(s != null);
    Contract.Requires(builder != null);
    Contract.Requires(locals != null);
    Contract.Requires(etran != null);
    Contract.Requires(!(s.Method is Constructor) || (s.Lhs.Count == 0 && actualReceiver != null));

    var tySubst = s.MethodSelect.TypeArgumentSubstitutionsWithParents();
    ProcessLhss(s.Lhs, true, true, builder, locals, etran, s, out var lhsBuilders, out var bLhss,
      out _, out _, out _, InitialLhsToCheck(s.OriginalInitialLhs, s.OriginalInitialLhsIsCopied));
    Contract.Assert(s.Lhs.Count == lhsBuilders.Count);
    Contract.Assert(s.Lhs.Count == bLhss.Count);
    var lhsTypes = new List<Type>();
    if (s.Method is Constructor) {
      lhsTypes.Add(s.Receiver.Type);
      bLhss.Add(actualReceiver);
    } else {
      for (int i = 0; i < s.Lhs.Count; i++) {
        var lhs = s.Lhs[i];
        // The call assigns to a temporary of the type of the out-parameter, which is converted to the type of the LHS below
        var formalOutType = s.Method.Outs[i].Type.Subst(tySubst);
        lhsTypes.Add(formalOutType);
        builder.Add(new CommentCmd("TrCallStmt: Adding lhs with type " + lhs.Type));
        if (bLhss[i] == null) {  // (in the current implementation, the second parameter "true" to ProcessLhss implies that all bLhss[*] will be null)
          // create temporary local and assign it to bLhss[i]
          string nm = CurrentIdGenerator.FreshId("$rhs##");
          var ty = TrType(formalOutType);
          var var = locals.GetOrCreate(nm, () => new Bpl.LocalVariable(lhs.Origin, new Bpl.TypedIdent(lhs.Origin, nm, ty)));
          bLhss[i] = new Bpl.IdentifierExpr(lhs.Origin, var.Name, ty);
        }
      }
    }
    Bpl.IdentifierExpr initHeap = null;
    // Inside an "old" expression, the heap is old($Heap), and the call (of a lemma) allocates nothing.
    var recordNewObjects = codeContext is IteratorDecl && etran.HeapExpr is Bpl.IdentifierExpr;
    if (recordNewObjects) {
      // var initHeap := $Heap;
      var initHeapVar = new Bpl.LocalVariable(s.Origin, new Bpl.TypedIdent(s.Origin, CurrentIdGenerator.FreshId("$initHeapCallStmt#"), Predef.HeapType));
      locals.Add(initHeapVar);
      initHeap = new Bpl.IdentifierExpr(s.Origin, initHeapVar);
      // initHeap := $Heap;
      builder.Add(Bpl.Cmd.SimpleAssign(s.Origin, initHeap, etran.HeapExpr));
    }
    builder.Add(new CommentCmd("TrCallStmt: Before ProcessCallStmt"));
    ProcessCallStmt(s, tySubst, actualReceiver, bLhss, lhsTypes, builder, locals, etran);
    builder.Add(new CommentCmd("TrCallStmt: After ProcessCallStmt"));
    // The type of the array may be a synonym, whose type arguments are not those of the array
    Type ElementType(Type arrayType) =>
      (options.Get(CommonOptionBag.LegacyHeapAssumptions) && arrayType.TypeArgs.Count != 0 ? arrayType : arrayType.NormalizeExpand()).TypeArgs[0];
    for (int i = 0; i < lhsBuilders.Count; i++) {
      var lhs = s.Lhs[i];
      Type lhsType, rhsTypeConstraint;
      if (lhs is IdentifierExpr) {
        var ide = (IdentifierExpr)lhs;
        lhsType = ide.Var.Type;
        rhsTypeConstraint = lhsType;
      } else if (lhs is MemberSelectExpr) {
        var fse = (MemberSelectExpr)lhs;
        var field = (Field)fse.Member;
        Contract.Assert(field != null);
        Contract.Assert(VisibleInScope(field));
        lhsType = field.Type;
        rhsTypeConstraint = lhsType.Subst(fse.TypeArgumentSubstitutionsWithParents());
      } else if (lhs is SeqSelectExpr) {
        var e = (SeqSelectExpr)lhs;
        lhsType = null;  // for arrays, always make sure the value assigned is boxed
        rhsTypeConstraint = ElementType(e.Seq.Type);
      } else {
        var e = (MultiSelectExpr)lhs;
        lhsType = null;  // for arrays, always make sure the value assigned is boxed
        rhsTypeConstraint = ElementType(e.Array.Type);
      }

      Bpl.Expr bRhs = bLhss[i];  // the RHS (bRhs) of the assignment to the actual call-LHS (lhs) was a LHS (bLhss[i]) in the Boogie call statement
      CheckSubrange(lhs.Origin, bRhs, lhsTypes[i], rhsTypeConstraint, null, builder, etran: etran);
      bRhs = lhsType == null
        ? BoxIfNecessary(lhs.Origin, bRhs, lhsTypes[i])
        : ConvertRepresentation(lhs.Origin, bRhs, lhsTypes[i], lhsType);

      lhsBuilders[i](bRhs, false, builder, etran);
    }
    if (recordNewObjects) {
      var iter = (IteratorDecl)codeContext;
      Contract.Assert(initHeap != null);
      CheckIteratorNewSetGrowth(s.Origin, "call", s.Method.Mod.Expressions, initHeap, builder, etran);
      RecordNewObjectsIn_New(s.Origin, iter, initHeap, etran.HeapCastToIdentifierExpr, builder, locals, etran);
    }
    builder.AddCaptureState(s);
  }

  void ProcessCallStmt(CallStmt cs, Dictionary<TypeParameter, Type> tySubst, Bpl.Expr bReceiver,
    List<Bpl.IdentifierExpr> Lhss, List<Type> LhsTypes,
    BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran) {

    Contract.Requires(cs != null);
    Contract.Requires(Lhss != null);
    Contract.Requires(LhsTypes != null);
    // Note, a Dafny class constructor is declared to have no output parameters, but it is encoded in Boogie as
    // having an output parameter.
    Contract.Requires(cs.Method is Constructor || cs.Method.Outs.Count == Lhss.Count);
    Contract.Requires(cs.Method is Constructor || cs.Method.Outs.Count == LhsTypes.Count);
    Contract.Requires(!(cs.Method is Constructor) || (cs.Method.Outs.Count == 0 && Lhss.Count == 1 && LhsTypes.Count == 1));
    Contract.Requires(builder != null);
    Contract.Requires(locals != null);
    Contract.Requires(etran != null);
    Contract.Requires(tySubst != null);
    var tok = GetToken(cs);
    var tyArgs = GetTypeParams(cs.Method);
    var dafnyReceiver = cs.Receiver;
    var method = cs.Method;
    var atLabel = cs.MethodSelect.AtLabel;
    var Args = cs.Args;

    // Figure out if the call is recursive or not, which will be used below to determine the need for a
    // termination check and the need to include an implicit _k-1 argument.
    bool isRecursiveCall = false;
    // consult the call graph to figure out if this is a recursive call
    var module = method.EnclosingClass.EnclosingModuleDefinition;
    if (codeContext != null && ModuleDefinition.InSameRecursiveGroup(module, currentModule)) {
      // Note, prefix lemmas are not recorded in the call graph, but their corresponding greatest lemmas are.
      // Similarly, an iterator is not recorded in the call graph, but its MoveNext method is.
      ICallable cllr =
        codeContext is PrefixLemma ? ((PrefixLemma)codeContext).ExtremeLemma :
        codeContext is IteratorDecl ? ((IteratorDecl)codeContext).Member_MoveNext :
        codeContext;
      if (ModuleDefinition.InSameSCC(method, cllr)) {
        isRecursiveCall = true;
      }
    }

    bool isCoCall = false;
    var callee = method;
    if (method is ExtremeLemma && isRecursiveCall) {
      isCoCall = true;
      callee = ((ExtremeLemma)method).PrefixLemma;
    } else if (method is PrefixLemma) {
      // An explicit prefix call uses the prefix contract, just like a co-call.
      isCoCall = true;
    }

    var ins = new List<Bpl.Expr>();
    if (Options.Get(CommonOptionBag.Referrers) && callee is not Lemma) {
      ins.Add(FunctionCall(tok, "+", Boogie.Type.Int, Id(tok, "depth"), One(tok)));
    }
    if (callee is TwoStateLemma) {
      ins.Add(etran.OldAt(atLabel).HeapExpr);
      ins.Add(etran.HeapExpr);
    }
    // Add type arguments
    ins.AddRange(TrTypeArgs(tySubst, tyArgs));

    // Translate receiver argument, if any
    Expression receiver = bReceiver == null ? dafnyReceiver : new BoogieWrapper(bReceiver, dafnyReceiver.Type);
    if (!method.IsStatic && method is not Constructor) {
      if (bReceiver == null) {
        TrStmt_CheckWellformed(dafnyReceiver, builder, locals, etran, true);
        if (!(dafnyReceiver is ThisExpr)) {
          CheckNonNull(dafnyReceiver.Origin, dafnyReceiver, builder, etran, null);
        }
        CheckReceiverInvariants(dafnyReceiver.Origin, method, dafnyReceiver, builder, etran);
      }
      var obj = etran.TrExpr(receiver);
      if (bReceiver == null) {
        obj = BoxifyForTraitParent(tok, obj, method, dafnyReceiver.Type);
      }
      ins.Add(obj);
    } else if (receiver is StaticReceiverExpr stexpr) {
      if (stexpr.ObjectToDiscard != null) {
        TrStmt_CheckWellformed(stexpr.ObjectToDiscard, builder, locals, etran, true);
      }
    }

    // Ideally, the modifies and decreases checks would be done after the precondition check,
    // but Boogie doesn't give us a hook for that.  So, we set up our own local variables here to
    // store the actual parameters.
    // Create a local variable for each formal parameter, and assign each actual parameter to the corresponding local
    var substMap = new Dictionary<IVariable, Expression>();
    var directSubstMap = new Dictionary<IVariable, Expression>();
    if (callee.Ins.Count == Args.Count) {
      RegisterCallbackLambdas(callee, receiver, Args, tySubst, etran);
    }
    for (int i = 0; i < callee.Ins.Count; i++) {
      var formal = callee.Ins[i];
      var local = new LocalVariable(formal.Origin, formal.Name + "#", formal.Type.Subst(tySubst), formal.IsGhost);
      local.type = local.SafeSyntacticType;  // resolve local here
      var localName = local.AssignUniqueName(CurrentDeclaration.IdGenerator);
      var ie = new IdentifierExpr(local.Origin, localName);
      ie.Var = local; ie.Type = ie.Var.Type;  // resolve ie here
      substMap.Add(formal, ie);
      locals.GetOrCreate(localName, () => new Bpl.LocalVariable(local.Origin, new Bpl.TypedIdent(local.Origin, localName, TrType(local.Type))));

      var param = (Bpl.IdentifierExpr)etran.TrExpr(ie);  // TODO: is this cast always justified?
      Bpl.Expr bActual;
      Expression dActual;
      if (i == 0 && method is ExtremeLemma && isRecursiveCall) {
        // Treat this call to M(args) as a call to the corresponding prefix lemma M#(_k - 1, args), so insert an argument here.
        var k = ((PrefixLemma)callee).K;
        var bplK = new Bpl.IdentifierExpr(k.Origin, k.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(k.Type));
        dActual = Expression.CreateSubtract(Expression.CreateIdentExpr(k), Expression.CreateNatLiteral(k.Origin, 1, k.Type));
        if (k.Type.IsBigOrdinalType) {
          bActual = FunctionCall(k.Origin, "ORD#Minus", Predef.BigOrdinalType,
            bplK,
            FunctionCall(k.Origin, "ORD#FromNat", Predef.BigOrdinalType, Bpl.Expr.Literal(1)));
        } else {
          bActual = Bpl.Expr.Sub(bplK, Bpl.Expr.Literal(1));
        }
      } else {
        Expression actual;
        if (method is ExtremeLemma && isRecursiveCall) {
          actual = Args[i - 1];
        } else {
          actual = Args[i];
        }

        if (actual is DefaultValueExpression) {
          builder.Add(TrAssumeCmd(actual.Origin, etran.CanCallAssumptionForVerification(actual)));
        } else {
          TrStmt_CheckWellformed(actual, builder, locals, etran, true);
        }
        builder.Add(new CommentCmd("ProcessCallStmt: CheckSubrange"));
        // Check the subrange without boxing
        var beforeBox = etran.TrExpr(actual);
        CheckSubrange(actual.Origin, beforeBox, actual.Type, formal.Type.Subst(tySubst), actual, builder, etran: etran);
        bActual = AdaptBoxing(actual.Origin, beforeBox, actual.Type, formal.Type.Subst(tySubst));
        dActual = actual;
      }
      directSubstMap.Add(formal, dActual);
      Bpl.Cmd cmd = Bpl.Cmd.SimpleAssign(formal.Origin, param, bActual);
      builder.Add(cmd);
      ins.Add(AdaptBoxing(ToDafnyToken(param.tok), param, formal.Type.Subst(tySubst), formal.Type));
    }

    // Check that every parameter is available in the state in which the method is invoked; this means checking that it has
    // the right type and is allocated.  These checks usually hold trivially, on account of that the Dafny language only gives
    // access to expressions of the appropriate type and that are allocated in the current state.  However, if the method is
    // invoked in the 'old' state or if the method invoked is a two-state lemma with a non-new parameter, then we need to
    // check that its arguments were all available at that time as well.
    if (etran.UsesOldHeap) {
      if (!method.IsStatic && !(method is Constructor)) {
        Bpl.Expr wh = AllocationObligation(receiver.Origin, etran.TrExpr(receiver), receiver.Type, etran);
        if (wh != null) {
          var desc = new IsAllocated("receiver argument", "in the state in which the method is invoked", receiver);
          builder.Add(Assert(receiver.Origin, wh, desc, builder.Context));
        }
      }
      for (int i = 0; i < Args.Count; i++) {
        Expression ee = Args[i];
        Bpl.Expr wh = AllocationObligation(ee.Origin, etran.TrExpr(ee), ee.Type, etran);
        if (wh != null) {
          var desc = new IsAllocated("argument", "in the state in which the method is invoked", ee);
          builder.Add(Assert(ee.Origin, wh, desc, builder.Context));
        }
      }
    } else if (method is TwoStateLemma) {
      if (!method.IsStatic) {
        Bpl.Expr wh = AllocationObligation(receiver.Origin, etran.TrExpr(receiver), receiver.Type, etran.OldAt(atLabel));
        if (wh != null) {
          var desc = new IsAllocated("receiver argument", "in the two-state lemma's previous state", receiver, atLabel);
          builder.Add(Assert(receiver.Origin, wh, desc, builder.Context));
        }
      }
      Contract.Assert(callee.Ins.Count == Args.Count);
      for (int i = 0; i < Args.Count; i++) {
        var formal = callee.Ins[i];
        if (formal.IsOld) {
          Expression ee = Args[i];
          Bpl.Expr wh = AllocationObligation(ee.Origin, etran.TrExpr(ee), ee.Type, etran.OldAt(atLabel));
          if (wh != null) {
            var pIdx = Args.Count == 1 ? "" : " at index " + i;
            var desc = new IsAllocated(
              $"argument{pIdx} for parameter '{formal.Name}'",
              "in the two-state lemma's previous state" + IsAllocated.HelperFormal(formal),
              ee,
              atLabel
            );
            builder.Add(Assert(ee.Origin, wh, desc, builder.Context));
          }
        }
      }
    }

    var directSub = new Substituter(null, directSubstMap, tySubst);

    // A call statement that is inherited is not checked again, see below
    var callIsFree = (assertionOnlyFilter != null && !assertionOnlyFilter(tok.ReportingRange.StartToken)) ||
      (module != currentModule && tok.IsInherited(currentModule) && !MustReverifyInheritedCode);

    // The "reads", "modifies" and "decreases" clauses of the callee are well-formed only where its precondition holds,
    // and that is checked only at the call command, after the checks of these clauses. So until then, the functions in
    // them can be called only if the precondition holds.
    Bpl.Expr calleePrecondition = null;
    Bpl.Expr UnderCalleePrecondition(Bpl.Expr canCall) {
      if (canCall is Bpl.LiteralExpr { IsTrue: true } || callee.Req.Count == 0 || callIsFree ||
          options.Get(CommonOptionBag.LegacyHeapAssumptions)) {
        return canCall;
      }
      if (calleePrecondition == null) {
        var preconditionEtran = method is TwoStateLemma ? etran.WithOld(etran.OldAt(atLabel)) : etran;
        var precondition = callee.Req.Select(req => Substitute(req.E, receiver, substMap, tySubst)).Aggregate((a, b) => Expression.CreateAnd(a, b));
        builder.Add(TrAssumeCmd(tok, preconditionEtran.CanCallAssumptionForVerification(precondition)));
        calleePrecondition = preconditionEtran.TrExpr(precondition);
      }
      return BplImp(calleePrecondition, canCall);
    }
    void CheckCalleeFrame(List<FrameExpression> frame, Bpl.IdentifierExpr enclosingFrame, ProofObligationDescription desc) =>
      CheckFrameSubset(tok, frame, receiver, substMap, etran, enclosingFrame,
        (t, e, d, q) => builder.Add(Assert(t, e, d, builder.Context, q)),
        (t, e) => builder.Add(TrAssumeCmd(t, frame.TrueForAll(fe => CanCallsHoldAnywhere(fe.E)) ? e : UnderCalleePrecondition(e))), desc, null);

    // Check that the reads clause of a subcall is a subset of the current reads frame,
    // but support the optimization that we don't define a reads frame at all if it's `reads *`. 
    if (etran.readsFrame != null) {
      // substitute actual args for parameters in description expression frames...
      var requiredFrames = callee.Reads.Expressions.ConvertAll(directSub.SubstFrameExpr);
      var desc = new ReadFrameSubset("call", requiredFrames, GetContextReadsFrames());

      // ... but that substitution isn't needed for frames passed to CheckFrameSubset
      var readsSubst = new Substituter(null, new Dictionary<IVariable, Expression>(), tySubst);
      CheckCalleeFrame(callee.Reads.Expressions.ConvertAll(readsSubst.SubstFrameExpr), etran.ReadsFrame(tok), desc);
    }

    // substitute actual args for parameters in description expression frames...
    var frameExpressions = callee.Mod.Expressions.ConvertAll(directSub.SubstFrameExpr);
    // Check that the modifies clause of a subcall is a subset of the current modifies frame,
    // but only if we're in a context that defines a modifies frame.
    if (codeContext is IMethodCodeContext methodCodeContext) {
      var desc = new ModifyFrameSubset(
        "call",
        frameExpressions,
        methodCodeContext.Modifies.Expressions
      );
      // ... but that substitution isn't needed for frames passed to CheckFrameSubset
      var modifiesSubst = new Substituter(null, new(), tySubst);
      CheckCalleeFrame(callee.Mod.Expressions.ConvertAll(modifiesSubst.SubstFrameExpr), etran.ModifiesFrame(tok), desc);
      CheckIteratorWrites(tok, "call", callee.Mod.Expressions.ConvertAll(modifiesSubst.SubstFrameExpr),
        receiver, substMap, builder, etran);
    }

    // Check termination
    if (isRecursiveCall) {
      Contract.Assert(codeContext != null);
      if (codeContext is DatatypeDecl) {
        builder.Add(Assert(InheritedTerminationOrigin(tok, method), Bpl.Expr.False, new IsNonRecursive(), builder.Context));
      } else {
        List<Expression> contextDecreases = codeContext.Decreases.Expressions;
        List<Expression> calleeDecreases = callee.Decreases.Expressions;
        // The caller's decreases clause is evaluated in the caller's state on entry, which old($Heap)
        // denotes in a method.  A two-state lemma or function cannot change the heap, and in it old($Heap)
        // is its previous heap, so there the state on entry is the current one.
        var oldCaller = codeContext is not (TwoStateLemma or TwoStateFunction);
        // The callee's decreases clause is evaluated in the callee's state, in which "old" denotes the
        // previous heap of a two-state lemma: the heap at its label, if the call has one.
        var calleeEtran = method is TwoStateLemma && atLabel != null ? etran.WithOld(etran.OldAt(atLabel)) : null;
        var callerEtran = builder.Context.CallerTerminationTranslator ?? etran;
        CheckCallTermination(InheritedTerminationOrigin(tok, method), contextDecreases, calleeDecreases, null, receiver, substMap, directSubstMap, tySubst, callerEtran, oldCaller, builder, codeContext.InferredDecreases, null,
          calleeEtran ?? etran, underCalleePrecondition: calleeDecreases.TrueForAll(e => CanCallsHoldAnywhere(e)) ? null : UnderCalleePrecondition);
      }
    }
    // Under --modular-termination, a co-call (a call of a prefix lemma from a greatest or least lemma's body) gets
    // the check of the global bounds too: the bounds order calls across modules, which no cluster sees.
    if (codeContext != null) {
      CheckModularTermination(tok, codeContext, callee, receiver, substMap, directSubstMap, tySubst,
        builder.Context.CallerTerminationTranslator ?? etran, builder, etran, UnderCalleePrecondition);
      if (callee.Ins.Count == Args.Count) {
        CheckCallbackArguments(tok, codeContext, callee, Args, receiver, substMap, tySubst,
          builder.Context.CallerTerminationTranslator ?? etran, builder, UnderCalleePrecondition);
      }
    }

    // Create variables to hold the output parameters of the call, so that appropriate unboxes can be introduced.
    var outs = new List<Bpl.IdentifierExpr>();
    var tmpOuts = new List<Bpl.IdentifierExpr>();
    if (method is Constructor) {
      tmpOuts.Add(null);
      outs.Add(Lhss[0]);
    } else {
      for (int i = 0; i < Lhss.Count; i++) {
        var bLhs = Lhss[i];
        if (ModeledAsBoxType(callee.Outs[i].Type) && !ModeledAsBoxType(LhsTypes[i])) {
          // we need an Unbox
          Bpl.LocalVariable var = new Bpl.LocalVariable(bLhs.tok, new Bpl.TypedIdent(bLhs.tok, CurrentIdGenerator.FreshId("$tmp##"), Predef.BoxType));
          locals.Add(var);
          Bpl.IdentifierExpr varIdE = new Bpl.IdentifierExpr(bLhs.tok, var.Name, Predef.BoxType);
          tmpOuts.Add(varIdE);
          outs.Add(varIdE);
        } else {
          tmpOuts.Add(null);
          outs.Add(bLhs);
        }
      }
    }

    AddReferencedMember(callee);
    if (isCoCall && callee is PrefixLemma prefixCallee) {
      // The CoCall procedure of a prefix lemma is declared with its least or greatest lemma.
      // Reference that declaration for calls from any other module, including ordinary imports.
      AddReferencedMember(prefixCallee.ExtremeLemma);
    }
    var calleeName = MethodName(callee, isCoCall ? MethodTranslationKind.CoCall : MethodTranslationKind.Call);
    var call = Call(builder.Context, tok, calleeName, ins, outs);
    proofDependencies?.AddProofDependencyId(call, tok, new CallDependency(cs));
    if (callIsFree) {
      // The call statement is inherited, so the refined module already checked that the precondition holds.  Note,
      // preconditions are not allowed to be strengthened, except if they use a predicate whose body has been strengthened.
      // But if the callee sits in a different module, then any predicate it uses will be treated as opaque (that is,
      // uninterpreted) anyway, so the refined module will have checked the call precondition for all possible definitions
      // of the predicate.
      call.IsFree = true;
    }
    if (options.Get(CommonOptionBag.ConsistentObligationChecks) && !call.IsFree) {
      call.callee = CheckedCallName(callee, isCoCall ? MethodTranslationKind.CoCall : MethodTranslationKind.Call);
      var callerProof = new BoogieStmtListBuilder(this, options, builder.Context);
      var purePreparation = true;
      var callEtran = method is TwoStateLemma
        ? etran.WithVerificationOldHeap(etran.OldAt(atLabel).HeapExpr) : etran;
      foreach (var requirement in ConjunctsOf(callee.Req)) {
        var instantiated = Substitute(requirement.E, receiver, substMap, tySubst);
        // TrStmt_CheckWellformed constructs the complete can-call support after
        // WF and before the sole actual check, as an immediate assertion does.
        // An extra early construction duplicates that support and consumes
        // expression-construction state before the assertion's preparation.
        // Rebase old expressions in the callee clause, but not old expressions
        // in the caller's decreases clause. The existing call termination check
        // above also keeps those two heap contexts separate.
        var lowering = LowerDeclaredProposition(instantiated, callerProof, locals, callEtran,
          callerTerminationTranslator: builder.Context.CallerTerminationTranslator ?? (method is TwoStateLemma ? etran : null));
        purePreparation &= lowering.PurePreparation;
        var (error, success) = CustomErrorMessage(requirement.Attributes);
        var direct = Substitute(requirement.E, receiver, directSubstMap, tySubst);
        var description = new PreconditionSatisfied(direct, error, success);
        foreach (var piece in lowering.Pieces) {
          if (piece.IsChecked) {
            callerProof.Add(Assert(new ForceCheckOrigin(ObligationOrigin(tok, piece.Tok)), piece.E,
              description, callerProof.Context with { AssertMode = AssertMode.Check }));
          }
        }
        if (lowering.SplitHappened) {
          // Publish only the established pre-call clause. Subsequent heap/out
          // havoc performs the normal invalidation of facts at the actual call.
          var summary = TrAssumeCmd(tok, lowering.Summary);
          proofDependencies?.AddProofDependencyId(summary, tok,
            new AssumptionDependency(false, "checked method precondition", instantiated));
          callerProof.Add(summary);
        }
      }
      if (purePreparation) {
        // Every check keeps all its preparation and preceding checked clauses.
        // Preparation-private facts do not become ambient facts for later code.
        // The original call interface publishes the original contract below.
        PathAsideBlock(tok, callerProof, builder);
      } else {
        // Preserve pre-existing outer effects for unsupported preparation,
        // including statement-expression reveals and visibility commands.
        builder.AppendAlreadyTranslated(callerProof, callerProof.Commands);
      }
    }
    builder.Add(call);

    // Unbox results as needed
    for (int i = 0; i < Lhss.Count; i++) {
      Bpl.IdentifierExpr bLhs = Lhss[i];
      Bpl.IdentifierExpr tmpVarIdE = tmpOuts[i];
      if (tmpVarIdE != null) {
        // Instead of an assignment:
        //    e := UnBox(tmpVar);
        // we use:
        //    havoc e; assume e == UnBox(tmpVar);
        // because that will reap the benefits of e's where clause, so that some additional type information will be known about
        // the out-parameter.
        Bpl.Cmd cmd = new Bpl.HavocCmd(bLhs.tok, [bLhs]);
        builder.Add(cmd);
        cmd = TrAssumeCmd(bLhs.tok, Bpl.Expr.Eq(bLhs, UnboxValue(bLhs.tok, tmpVarIdE, LhsTypes[i])));
        builder.Add(cmd);
      }
    }
  }
}
