using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using DafnyCore.Verifier;
using Microsoft.Boogie;
using static Microsoft.Dafny.Util;
using Bpl = Microsoft.Boogie;
using PODesc = Microsoft.Dafny.ProofObligationDescription;
using static Microsoft.Dafny.GenericErrors;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {

  void AddFunctionAxiom(Bpl.Function boogieFunction, Function f, Expression body) {
    Contract.Requires(f != null);
    Contract.Requires(body != null);

    var ax = GetFunctionAxiom(f, body, null);
    AddOtherDefinition(boogieFunction, ax);
    if (f is PrefixPredicate { IsOpaque: true, K.Type.IsBigOrdinalType: true }) {
      AddOtherDefinition(boogieFunction, GetFunctionAxiom(f, body, null, true));
    }
    // TODO(namin) Is checking f.Reads.Count==0 excluding Valid() of BinaryTree in the right way?
    //             I don't see how this in the decreasing clause would help there.
    if (!(f is ExtremePredicate) && f.CoClusterTarget == Function.CoCallClusterInvolvement.None && f.Reads.Expressions.Count == 0) {
      var FVs = new HashSet<IVariable>();
      Type usesThis = null;
      bool dontCare0 = false, dontCare1 = false;
      var dontCareHeapAt = new HashSet<Label>();
      foreach (var e in f.Decreases.Expressions) {
        FreeVariablesUtil.ComputeFreeVariables(options, e, FVs, ref dontCare0, ref dontCare1, dontCareHeapAt, ref usesThis, false);
      }

      var allFormals = new List<Formal>();
      var decs = new List<Formal>();
      if (f.IsStatic) {
        Contract.Assert(usesThis == null);
      } else {
        var surrogate = new ThisSurrogate(f.Origin, ModuleResolver.GetReceiverType(f.Origin, f));
        allFormals.Add(surrogate);
        if (usesThis != null) {
          decs.Add(surrogate);
        }
      }
      foreach (var formal in f.Ins) {
        allFormals.Add(formal);
        if (FVs.Contains(formal)) {
          decs.Add(formal);
        }
      }

      Contract.Assert(decs.Count <= allFormals.Count);
      if (0 < decs.Count && decs.Count < allFormals.Count) {
        var decreasesAxiom = GetFunctionAxiom(f, body, decs);
        AddOtherDefinition(boogieFunction, decreasesAxiom);
      }

      var formalsAxiom = GetFunctionAxiom(f, body, allFormals);
      AddOtherDefinition(boogieFunction, formalsAxiom);
    }
  }

  void AddFunctionConsequenceAxiom(Boogie.Function boogieFunction, Function f, List<AttributedExpression> ens) {
    Contract.Requires(f != null);
    Contract.Requires(Predef != null);
    Contract.Requires(f.EnclosingClass != null);

    bool readsHeap = f.ReadsHeap;
    foreach (AttributedExpression e in f.Req.Concat(ens)) {
      readsHeap = readsHeap || UsesHeap(e.E);
    }

    ExpressionTranslator etranHeap;
    ExpressionTranslator etran;
    Bpl.BoundVariable bvPrevHeap = null;
    if (f is TwoStateFunction) {
      bvPrevHeap = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$prevHeap", Predef.HeapType));
      etran = new ExpressionTranslator(this, Predef,
        f.ReadsHeap ? new Bpl.IdentifierExpr(f.Origin, Predef.HeapVarName, Predef.HeapType) : null,
        new Bpl.IdentifierExpr(f.Origin, bvPrevHeap), f);
      etranHeap = etran;
    } else {
      etranHeap = new ExpressionTranslator(this, Predef, f.Origin, f);
      etran = readsHeap ? etranHeap : new ExpressionTranslator(this, Predef, (Bpl.Expr)null, f);
    }

    // This method generates the Consequence Axiom, which has information about the function's
    // return type and postconditions.
    //
    // axiom  // consequence axiom
    //   (forall s, $Heap, formals ::                  // let args := $Heap,formals
    //       { f(s, args) }
    //       f#canCall(args)
    //       ==>
    //       ens &&
    //       OlderCondition &&
    //       f(s, args)-has-the-expected type);
    //
    // where:
    //
    // OlderCondition is added if the function has some 'older' parameters.
    //
    // Note, an antecedent $Heap[this,alloc] is intentionally left out:  including it would only weaken
    // the axiom.  Moreover, leaving it out does not introduce any soundness problem, because the Dafny
    // allocation statement changes only an allocation bit and then re-assumes $IsGoodHeap; so if it is
    // sound after that, then it would also have been sound just before the allocation.
    //
    List<Bpl.Expr> tyargs;
    var formals = MkTyParamBinders(GetTypeParams(f), out tyargs);
    var args = new List<Bpl.Expr>();
    var olderInParams = new List<Bpl.Variable>(); // for use with older-condition
    Bpl.BoundVariable layer;
    if (f.IsFuelAware()) {
      layer = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$ly", Predef.LayerType));
      formals.Add(layer);
      etran = etran.WithCustomFuelSetting(new CustomFuelSettings { { f, new FuelSetting(this, 0, new Bpl.IdentifierExpr(f.Origin, layer)) } });
      //etran = etran.WithLayer(new Bpl.IdentifierExpr(f.Tok, layer));
      // Note, "layer" is not added to "args" here; rather, that's done below, as needed
    } else {
      layer = null;
    }

    Bpl.BoundVariable reveal;
    if (f.IsOpaque || f.IsMadeImplicitlyOpaque(options)) {
      reveal = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$reveal", Boogie.Type.Bool));
      formals.Add(reveal);
    } else {
      reveal = null;
    }

    if (f is TwoStateFunction) {
      Contract.Assert(bvPrevHeap != null);
      formals.Add(bvPrevHeap);
      args.Add(etran.Old.HeapExpr);
    }
    var bvHeap = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, Predef.HeapVarName, Predef.HeapType));
    if (f.ReadsHeap) {
      args.Add(new Bpl.IdentifierExpr(f.Origin, bvHeap));
    }
    // ante:  $IsGoodHeap($Heap) && $HeapSucc($prevHeap, $Heap) && this != null && formals-have-the-expected-types &&
    if (readsHeap) {
      formals.Add(bvHeap);
    }

    Bpl.Expr parametersIsAlloc = Bpl.Expr.True;
    Bpl.Expr argumentsAllocated = Bpl.Expr.True; // the part of "parametersIsAlloc" about allocation
    if (!f.IsStatic) {
      var bvThis = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, etran.This, TrReceiverType(f)));
      formals.Add(bvThis);
      olderInParams.Add(bvThis);
      var bvThisIdExpr = new Bpl.IdentifierExpr(f.Origin, bvThis);
      args.Add(bvThisIdExpr);
      // add well-typedness conjunct to antecedent
      Type thisType = ModuleResolver.GetReceiverType(f.Origin, f);
      Bpl.Expr wh = GetWhereClause(f.Origin, bvThisIdExpr, thisType, f is TwoStateFunction ? etranHeap.Old : etranHeap, ISALLOC, true);
      if (wh != null) {
        parametersIsAlloc = BplAnd(parametersIsAlloc, wh);
        argumentsAllocated = BplAnd(argumentsAllocated, wh);
      }
    }
    foreach (Formal p in f.Ins) {
      var bv = new Bpl.BoundVariable(p.Origin, new Bpl.TypedIdent(p.Origin, p.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(p.Type)));
      Bpl.Expr formal = new Bpl.IdentifierExpr(p.Origin, bv);
      formals.Add(bv);
      olderInParams.Add(bv);
      args.Add(formal);
      var wh = GetWhereClause(p.Origin, formal, p.Type, p.IsOld ? etranHeap.Old : etranHeap, ISALLOC);
      if (wh != null) {
        parametersIsAlloc = BplAnd(parametersIsAlloc, wh);
      }
      if (p.Type.MayInvolveReferences) {
        argumentsAllocated = BplAnd(argumentsAllocated,
          GetWhereClause(p.Origin, formal, p.Type, p.IsOld ? etranHeap.Old : etranHeap, ISALLOC, true) ?? Bpl.Expr.True);
      }
    }

    Bpl.Expr funcAppl;
    {
      var funcID = new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName, TrType(f.ResultType));
      var funcArgs = new List<Bpl.Expr>();
      funcArgs.AddRange(tyargs);
      if (layer != null) {
        funcArgs.Add(new Bpl.IdentifierExpr(f.Origin, layer));
      }

      if (reveal != null) {
        funcArgs.Add(new Bpl.IdentifierExpr(f.Origin, reveal));
      }

      funcArgs.AddRange(args);
      funcAppl = new Bpl.NAryExpr(f.Origin, new Bpl.FunctionCall(funcID), funcArgs);
    }

    var canCallFuncID = new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName + "#canCall", Bpl.Type.Bool);
    var canCall = new Bpl.NAryExpr(f.Origin, new Bpl.FunctionCall(canCallFuncID), Concat(tyargs, args));

    Bpl.Expr post = Bpl.Expr.True;
    // substitute function return value with the function call.
    var substMap = new Dictionary<IVariable, Expression>();
    if (f.Result != null) {
      substMap.Add(f.Result, new BoogieWrapper(funcAppl, f.ResultType));
    }
    foreach (AttributedExpression p in ens) {
      var bodyWithSubst = Substitute(p.E, null, substMap);
      var canCallEns = etran.CanCallAssumption(bodyWithSubst);
      post = BplAnd(post, canCallEns);
      var q = etran.TrExpr(bodyWithSubst);
      post = BplAnd(post, q);
    }
    var (olderParameterCount, olderCondition) = OlderCondition(f, funcAppl, olderInParams);
    if (olderParameterCount != 0) {
      post = BplAnd(post, olderCondition);
    }
    Bpl.Expr whr = GetWhereClause(f.Origin, funcAppl, f.ResultType, etran, NOALLOC);
    if (whr != null) { post = BplAnd(post, whr); }

    if (RemoveLit(post) != Bpl.Expr.True) {
      var axBody = BplImp(canCall, post);
      var tr = BplTriggerHeap(this, f.Origin, funcAppl, readsHeap && !f.ReadsHeap ? etran.HeapExpr : null);
      var ax = BplForall(f.Origin, [], formals, null, tr, axBody);
      AddOtherDefinition(boogieFunction, new Bpl.Axiom(f.Origin, ax, "consequence axiom for " + f.FullSanitizedName));
    }

    if (f.ResultType.MayInvolveReferences) {
      whr = GetWhereClause(f.Origin, funcAppl, f.ResultType, etranHeap, ISALLOC, true);
      Contract.Assert(whr != null); // since f.ResultType involves references, there should be an ISALLOC where clause
      if (whr != null) {
        Bpl.Expr ante = canCall;
        Bpl.Trigger applicationTrigger = null;
        if (readsHeap) {
          Contract.Assert(formals.Contains(bvHeap));
          if (!options.Get(CommonOptionBag.LegacyHeapAssumptions)) {
            // All parameters are included in the CanCall, but it does not say that they are allocated in the heap. It also
            // holds for the function in a state before its arguments were allocated, for example by way of F#requires.
            ante = BplAnd(ante, argumentsAllocated);
            ante = BplAnd(ante, FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etranHeap.HeapExpr));
            if (f is TwoStateFunction) {
              ante = BplAnd(ante, HeapSameOrSucc(etranHeap.Old.HeapExpr, etranHeap.HeapExpr));
            }
          }
        } else {
          // CanCall does not include the heap parameter but, since we will quantify over a heap, we need to
          // make sure the other parameters are connected to that heap
          Contract.Assert(f is not TwoStateFunction);
          var goodHeap = FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etranHeap.HeapExpr);
          // With --additional-axioms, the axiom of a function whose parameters, receiver included, hold no
          // references is also instantiated where the function is applied, so that what it says about the
          // allocation of the result is available without a mention of $IsAlloc of the result
          // (erniecohen/dafny#95).  The application mentions every bound variable but the heap, and a
          // pattern must not be closed.  The option is checked before anything is built.
          if (options.Get(CommonOptionBag.AdditionalAxioms) && parametersIsAlloc == Bpl.Expr.True) {
            applicationTrigger = new Bpl.Trigger(f.Origin, true, formals.Count == 0 ? [goodHeap] : [funcAppl, goodHeap]);
          }
          ante = BplAnd(ante, parametersIsAlloc);
          formals = Util.Cons(bvHeap, formals);
          ante = BplAnd(ante, goodHeap);
        }

        var axBody = BplImp(ante, whr);
        var triggers = BplTrigger(whr);
        if (applicationTrigger != null) {
          triggers.AddLast(applicationTrigger);
        }
        var ax = BplForall(f.Origin, [], formals, null, triggers, axBody);
        var allocConsequenceAxiom = new Bpl.Axiom(f.Origin, ax, "alloc consequence axiom for " + f.FullSanitizedName);
        AddOtherDefinition(boogieFunction, allocConsequenceAxiom);
      }
    }
  }

  /// <summary>
  /// The list of formals "lits" is allowed to contain an object of type ThisSurrogate, which indicates that
  /// the receiver parameter of the function should be included among the lit formals.
  ///
  /// With "limitStageOnly", "f" is an opaque prefix predicate over ORDINAL, and the axiom gives only the meaning of f#[k] at a
  /// limit ordinal k (see PrefixSubstitution). That meaning is the same for every extreme predicate, so the axiom holds
  /// whether or not "f" is revealed. An extreme lemma needs it: what the lemma reveals in its body is not revealed where the
  /// generated prefix lemma considers a limit ordinal.
  /// </summary>
  private Axiom GetFunctionAxiom(Function f, Expression body, List<Formal> lits, bool limitStageOnly = false) {
    Contract.Requires(f != null);
    Contract.Requires(Predef != null);
    Contract.Requires(f.EnclosingClass != null);
    Contract.Ensures((Contract.Result<Axiom>() == null) == (body == null)); // return null iff body is null

    // This method generates the Definition Axiom, suitably modified according to the optional "lits".
    //
    // axiom  // definition axiom
    //   (forall s, $Heap, formals ::                  // let args := $Heap,formals
    //       { f(Succ(s), args) }                      // (*)
    //       f#canCall(args)
    //       ==>
    //       BODY-can-make-its-calls &&
    //       f(Succ(s), args) == BODY);                // (*)
    //
    // NOTE: this is lifted out to a #requires function for intra module calls,
    //       and used in the function pseudo-handles for top level functions.
    //       For body-less functions, this is emitted when body is null.
    //
    // BODY
    // means:
    //   the body of f translated with "s" as the layer argument
    //
    // The variables "formals" are the formals of function "f".
    // The list "args" is the list of formals of function "f".
    //
    // The translation of "body" uses "s" as the layer argument for intra-cluster calls and the default layer argument
    // (which is Succ(0)) for other calls.  Usually, the layer argument in the LHS of the definition (and also in the trigger,
    // see the two occurrences of (*) above) use Succ(s) as the layer argument.  However, if "lits" are specified, then
    // then the argument used is just "s" (in both the LHS and trigger).
    //
    // Note, an antecedent $Heap[this,alloc] is intentionally left out:  including it would only weaken
    // the axiom.  Moreover, leaving it out does not introduce any soundness problem, because the Dafny
    // allocation statement changes only an allocation bit and then re-assumes $IsGoodHeap; so if it is
    // sound after that, then it would also have been sound just before the allocation.
    //

    bool readsHeap = f.ReadsHeap;
    foreach (AttributedExpression e in f.Req) {
      readsHeap = readsHeap || UsesHeap(e.E);
    }

    if (body != null && UsesHeap(body)) {
      readsHeap = true;
    }

    ExpressionTranslator etran;
    Bpl.BoundVariable bvPrevHeap = null;
    if (f is TwoStateFunction) {
      bvPrevHeap = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$prevHeap", Predef.HeapType));
      etran = new ExpressionTranslator(this, Predef,
        f.ReadsHeap ? new Bpl.IdentifierExpr(f.Origin, Predef.HeapVarName, Predef.HeapType) : null,
        new Bpl.IdentifierExpr(f.Origin, bvPrevHeap), f);
    } else {
      etran = f.ReadsHeap
        ? new ExpressionTranslator(this, Predef, f.Origin, f)
        : new ExpressionTranslator(this, Predef, readsHeap ? NewOneHeapExpr(f.Origin) : null, f);
    }

    // quantify over the type arguments, and add them first to the arguments
    List<Bpl.Expr> args = [];
    List<Bpl.Expr> tyargs = GetTypeArguments(f, null).ConvertAll(TypeToTy);

    var forallFormals = MkTyParamBinders(GetTypeParams(f), out _);
    var funcFormals = MkTyParamBinders(GetTypeParams(f), out _);
    var reqFuncArguments = new List<Bpl.Expr>(tyargs);

    Bpl.BoundVariable layer;
    Bpl.BoundVariable reveal;
    if (f.IsFuelAware()) {
      layer = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$ly", Predef.LayerType));
      forallFormals.Add(layer);
      funcFormals.Add(layer);
      reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Origin, layer));
      // Note, "layer" is not added to "args" here; rather, that's done below, as needed
    } else {
      layer = null;
    }

    if (f.IsOpaque || f.IsMadeImplicitlyOpaque(options)) {
      reveal = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, "$reveal", Boogie.Type.Bool));
      //funcFormals.Add(reveal);
      //reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Tok, reveal));
      // Note, "reveal" is not added to "args" here; rather, that's done below, as needed
    } else {
      reveal = null;
    }

    Bpl.Expr ante = Bpl.Expr.True;
    if (f is TwoStateFunction) {
      Contract.Assert(bvPrevHeap != null);
      forallFormals.Add(bvPrevHeap);
      funcFormals.Add(bvPrevHeap);
      args.Add(etran.Old.HeapExpr);
      reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Origin, bvPrevHeap));
      // ante:  $IsGoodHeap($prevHeap) &&
      ante = BplAnd(ante, FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etran.Old.HeapExpr));
    }

    if (f.ReadsHeap) {
      var bv = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, Predef.HeapVarName, Predef.HeapType));
      funcFormals.Add(bv);
      args.Add(new Bpl.IdentifierExpr(f.Origin, bv));
      reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Origin, bv));

      // ante:  $IsGoodHeap($Heap) && $HeapSucc($prevHeap, $Heap) && this != null && formals-have-the-expected-types &&
      forallFormals.Add(bv);
      var goodHeap = FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etran.HeapExpr);
      ante = BplAnd(ante, goodHeap);
      if (f is TwoStateFunction) {
        ante = BplAnd(ante, HeapSucc(etran.Old.HeapExpr, etran.HeapExpr));
      }
    }

    // ante:  conditions on bounded type parameters
    foreach (var typeBoundAxiom in TypeBoundAxioms(f.Origin, Concat(f.EnclosingClass.TypeArgs, f.TypeArgs))) {
      ante = BplAnd(ante, typeBoundAxiom);
    }

    Expression receiverReplacement = null;
    if (!f.IsStatic) {
      var bvThis = new Bpl.BoundVariable(f.Origin, new Bpl.TypedIdent(f.Origin, etran.This, TrReceiverType(f)));
      forallFormals.Add(bvThis);
      funcFormals.Add(bvThis);
      reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Origin, bvThis));
      var bvThisIdExpr = new Bpl.IdentifierExpr(f.Origin, bvThis);
      if (lits != null && lits.Exists(p => p is ThisSurrogate)) {
        args.Add(Lit(bvThisIdExpr));
        var th = new ThisExpr(f);
        var l = new UnaryOpExpr(f.Origin, UnaryOpExpr.Opcode.Lit, th) {
          Type = th.Type
        };
        receiverReplacement = l;
      } else {
        args.Add(bvThisIdExpr);
      }

      // add well-typedness conjunct to antecedent
      Type thisType = ModuleResolver.GetReceiverType(f.Origin, f);
      Bpl.Expr wh = BplAnd(
        ReceiverNotNull(bvThisIdExpr),
        (f is TwoStateFunction ? etran.Old : etran).GoodRef(f.Origin, bvThisIdExpr, thisType));
      ante = BplAnd(ante, wh);
    }

    var typeMap = new Dictionary<TypeParameter, Type>();
    var anteReqAxiom = ante; // note that antecedent so far is the same for #requires axioms, even the receiver parameter of a two-state function
    var substMap = new Dictionary<IVariable, Expression>();
    foreach (Formal p in f.Ins) {
      var pType = p.Type.Subst(typeMap);
      var bv = new Bpl.BoundVariable(p.Origin,
        new Bpl.TypedIdent(p.Origin, p.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(pType)));
      forallFormals.Add(bv);
      funcFormals.Add(bv);
      reqFuncArguments.Add(new Bpl.IdentifierExpr(f.Origin, bv));
      Bpl.Expr formal = new Bpl.IdentifierExpr(p.Origin, bv);
      if (lits != null && lits.Contains(p) && !substMap.ContainsKey(p)) {
        args.Add(Lit(formal));
        var ie = new IdentifierExpr(p.Origin, p.AssignUniqueName(f.IdGenerator));
        ie.Var = p;
        ie.Type = ie.Var.Type;
        var l = new UnaryOpExpr(p.Origin, UnaryOpExpr.Opcode.Lit, ie);
        l.Type = ie.Var.Type;
        substMap.Add(p, l);
      } else {
        args.Add(formal);
      }

      // add well-typedness conjunct to antecedent
      Bpl.Expr wh = GetWhereClause(p.Origin, formal, pType, p.IsOld ? etran.Old : etran, NOALLOC);
      if (wh != null) {
        ante = BplAnd(ante, wh);
      }

      wh = GetWhereClause(p.Origin, formal, pType, etran, NOALLOC);
      if (wh != null) {
        anteReqAxiom = BplAnd(anteReqAxiom, wh);
      }
    }

    Bpl.Expr pre = Bpl.Expr.True;
    foreach (AttributedExpression req in ConjunctsOf(f.Req)) {
      pre = BplAnd(pre, etran.TrExpr(Substitute(req.E, receiverReplacement, substMap)));
    }
    if (f is MemberInvariant invariant) {
      // Issue 105: an invariant is well formed where the invariants before it hold, as successive requires clauses
      // are (see EarlierInvariants), so they are its precondition, and its #requires, with the #canCall that gives,
      // holds only where they do
      foreach (var earlier in InvariantTypeDecl.EarlierInvariants(invariant)) {
        pre = BplAnd(pre, etran.TrExpr(Substitute(earlier, receiverReplacement, substMap)));
      }
    }

    var preReqAxiom = pre;
    if (f is TwoStateFunction) {
      // Checked preconditions that old parameters really existed in previous state
      var index = 0;
      Bpl.Expr preRA = Bpl.Expr.True;
      foreach (var formal in f.Ins) {
        if (formal.IsOld) {
          var dafnyFormalIdExpr = new IdentifierExpr(formal.Origin, formal);
          preRA = BplAnd(preRA, MkIsAlloc(etran.TrExpr(dafnyFormalIdExpr), formal.Type, etran.Old.HeapExpr));
        }

        index++;
      }

      preReqAxiom = BplAnd(preRA, pre);
    }

    var canCallFuncID = new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName + "#canCall", Bpl.Type.Bool);
    var useViaCanCall = new Bpl.NAryExpr(f.Origin, new Bpl.FunctionCall(canCallFuncID), Concat(tyargs, args));

    // Add the precondition function and its axiom (which is equivalent to the anteReqAxiom)
    if (body == null || (RevealedInScope(f) && lits == null && !limitStageOnly)) {
      var precondF = new Bpl.Function(f.Origin,
        RequiresName(f), [],
        funcFormals.ConvertAll(v => (Bpl.Variable)BplFormalVar(null, v.TypedIdent.Type, true)),
        BplFormalVar(null, Bpl.Type.Bool, false));
      sink.AddTopLevelDeclaration(precondF);

      var appl = FunctionCall(f.Origin, RequiresName(f), Bpl.Type.Bool, reqFuncArguments);
      Bpl.Trigger trig = BplTriggerHeap(this, f.Origin, appl, f.ReadsHeap ? etran.HeapExpr : null);
      // axiom (forall params :: { f#requires(params) }  ante ==> f#requires(params) == pre);
      AddOtherDefinition(precondF, new Axiom(f.Origin,
        BplForall(forallFormals, trig, BplImp(anteReqAxiom, Bpl.Expr.Eq(appl, preReqAxiom))),
        "#requires axiom for " + f.FullSanitizedName));

      if (!GuardsNullaryCanCall(reqFuncArguments)) {
        AddOtherDefinition(precondF, new Bpl.Axiom(f.Origin,
          BplForall(f.Origin, [], forallFormals, null, trig, Bpl.Expr.Imp(appl, useViaCanCall)),
          "#requires ==> #canCall for " + f.FullSanitizedName));
      }
    }

    if (body == null || !RevealedInScope(f)) {
      return null;
    }

    // useViaCanCall: f#canCall(args)
    ante = useViaCanCall;

    Bpl.Expr funcAppl;
    {
      var funcID = new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName, TrType(f.ResultType));
      var funcArgs = new List<Bpl.Expr>();
      funcArgs.AddRange(tyargs);
      if (layer != null) {
        var ly = new Bpl.IdentifierExpr(f.Origin, layer);
        //if (lits == null) {
        funcArgs.Add(LayerSucc(ly));
        //} else {
        //  funcArgs.Add(ly);
        //}
      }

      if (limitStageOnly) {
        forallFormals.Add(reveal);
        funcArgs.Add(new Bpl.IdentifierExpr(f.Origin, reveal));
      } else if (reveal != null) {
        funcArgs.Add(new Bpl.LiteralExpr(f.Origin, true));
      }

      funcArgs.AddRange(args);
      funcAppl = new Bpl.NAryExpr(f.Origin, new Bpl.FunctionCall(funcID), funcArgs);
    }

    Bpl.Trigger tr = BplTriggerHeap(this, f.Origin, funcAppl, f.ReadsHeap ? etran.HeapExpr : null);
    Bpl.Expr tastyVegetarianOption; // a.k.a. the "meat" of the operation :)
    if (!RevealedInScope(f)) {
      tastyVegetarianOption = Bpl.Expr.True;
    } else {
      var bodyWithSubst = Substitute(body, receiverReplacement, substMap);
      if (f is PrefixPredicate) {
        var pp = (PrefixPredicate)f;
        if (limitStageOnly) {
          var (isLimit, limitCalls) = PrefixLimitStage(pp);
          ante = BplAnd(ante, etran.TrExpr(isLimit));
          bodyWithSubst = limitCalls;
        } else {
          bodyWithSubst = PrefixSubstitution(pp, bodyWithSubst);
        }
      }

      Bpl.Expr ly = null;
      if (layer != null) {
        ly = new Bpl.IdentifierExpr(f.Origin, layer);
        if (lits != null) {
          // Lit axiom doesn't consume any fuel
          ly = LayerSucc(ly);
        }
      }

      var etranBody = layer == null ? etran : etran.LimitedFunctions(f, ly);
      var trbody = AdaptBoxing(f.Origin, etranBody.TrExpr(bodyWithSubst), f.Body.Type, f.ResultType);
      tastyVegetarianOption = BplAnd(etranBody.CanCallAssumption(bodyWithSubst),
        BplAnd(TrFunctionSideEffect(bodyWithSubst, etranBody), Bpl.Expr.Eq(funcAppl, trbody)));
    }

    QKeyValue kv = null;
    if (lits != null) {
      kv = new QKeyValue(f.Origin, "weight", new List<object>() { Bpl.Expr.Literal(3) }, null);
    }

    Bpl.Expr ax = BplForall(f.Origin, [], forallFormals, kv, tr,
      BplImp(ante, tastyVegetarianOption));
    string comment;
    comment = (limitStageOnly ? "limit-stage axiom for " : "definition axiom for ") + f.FullSanitizedName;
    if (lits != null) {
      if (lits.Count == f.Ins.Count + (f.IsStatic ? 0 : 1)) {
        comment += " for all literals";
      } else {
        comment += " for decreasing-related literals";
      }
    }

    if (RevealedInScope(f)) {
      comment += " (revealed)";
    } else {
      comment += " (opaque)";
    }
    var axe = new Axiom(f.Origin, ax, comment) {
      CanHide = true
    };
    if (proofDependencies == null) {
      return axe;
    }

    proofDependencies.SetCurrentDefinition(f.FullSanitizedName, f);
    proofDependencies.AddProofDependencyId(axe, f.Origin, new FunctionDefinitionDependency(f));
    return axe;
  }


  Expr TrFunctionSideEffect(Expression expr, ExpressionTranslator etran) {
    Expr e = Bpl.Expr.True;
    if (expr is StmtExpr) {
      // if there is a call to reveal_ lemma, we need to record its side effect.
      var stmt = ((StmtExpr)expr).S;
      e = TrFunctionSideEffect(stmt, etran);
    }
    return e;
  }

  Expr TrFunctionSideEffect(Statement stmt, ExpressionTranslator etran) {
    Expr e = Bpl.Expr.True;
    e = TrStmtSideEffect(e, stmt, etran);
    foreach (var ss in stmt.SubStatements) {
      e = TrStmtSideEffect(e, ss, etran);
    }
    return e;
  }



  /// <summary>
  /// Whether the fact "F#requires(args) ==> F#canCall(args)" is stated only for the precondition of the function value F,
  /// because "args" is empty.  With arguments the fact is a quantifier that is instantiated for a term F#requires(args),
  /// and only the precondition of a function value gives such a term.  Without arguments there is nothing to quantify
  /// over, and the fact would hold everywhere, also in the checks of F, which would then assume what they are to prove.
  /// The hidden --legacy-unguarded-nullary-can-call states it everywhere.
  /// See https://github.com/erniecohen/dafny/issues/819.
  /// </summary>
  private bool GuardsNullaryCanCall(List<Bpl.Expr> args) {
    return args.Count == 0 && !options.Get(CommonOptionBag.LegacyUnguardedNullaryCanCall);
  }

  public string FunctionHandle(Function f) {
    Contract.Requires(f != null);
    string name;
    if (functionHandles.TryGetValue(f, out name)) {
      Contract.Assert(name != null);
    } else {
      name = f.FullSanitizedName + "#Handle";
      functionHandles[f] = name;
      var vars = MkTyParamBinders(GetTypeParams(f), out var args);
      var argsRequires = new List<Bpl.Expr>(args); // Requires don't have reveal parameters
      var formals = MkTyParamFormals(GetTypeParams(f), false, true);
      var tyargs = new List<Bpl.Expr>();
      foreach (var fm in f.Ins) {
        tyargs.Add(TypeToTy(fm.Type));
      }
      tyargs.Add(TypeToTy(f.ResultType));
      if (f.IsFuelAware()) {
        vars.Add(BplBoundVar("$ly", Predef.LayerType, out var ly));
        args.Add(ly);
        argsRequires.Add(ly);
        formals.Add(BplFormalVar("$fuel", Predef.LayerType, true));
        AddFuelSuccSynonymAxiom(f, true);
      }
      if (f.IsOpaque || f.IsMadeImplicitlyOpaque(options)) {
        vars.Add(BplBoundVar("$reveal", Boogie.Type.Bool, out var reveal));
        args.Add(reveal);
        formals.Add(BplFormalVar("$reveal", Boogie.Type.Bool, true));
      }

      Func<List<Bpl.Expr>, List<Bpl.Expr>> SnocSelf = x => x;
      Func<List<Bpl.Expr>, List<Bpl.Expr>> SnocPrevH = x => x;
      Expression selfExpr;
      Bpl.Expr prevHeapVar = null, selfVar = null;
      Dictionary<IVariable, Expression> rhs_dict = new Dictionary<IVariable, Expression>();
      Bpl.Expr handlePrevHeap = null;
      if (f is TwoStateFunction) {
        // also add previous-heap to the list of fixed arguments of the handle
        handlePrevHeap = BplBoundVar("$prevHeap", Predef.HeapType, vars);
        prevHeapVar = handlePrevHeap;
        formals.Add(BplFormalVar("h", Predef.HeapType, true));
        SnocPrevH = xs => Snoc(xs, handlePrevHeap);
      }
      if (f.IsStatic) {
        selfExpr = null;
      } else {
        var selfTy = TrType(UserDefinedType.FromTopLevelDecl(f.Origin, f.EnclosingClass));
        var self = BplBoundVar("$self", selfTy, vars);
        selfVar = self;
        formals.Add(BplFormalVar("self", selfTy, true));
        SnocSelf = xs => Snoc(xs, self);
        var wrapperType = UserDefinedType.FromTopLevelDecl(f.Origin, f.EnclosingClass);
        selfExpr = new BoogieWrapper(self, wrapperType);
      }

      // F#Handle(Ty, .., Ty, LayerType, ref) : HandleType
      sink.AddTopLevelDeclaration(
        new Bpl.Function(f.Origin, name, formals, BplFormalVar(null, Predef.HandleType, false)));

      var bvars = new List<Bpl.Variable>();
      var lhs_args = new List<Bpl.Expr>();
      var rhs_args = new List<Bpl.Expr>();
      var func_vars = new List<Bpl.Variable>();
      var func_args = new List<Bpl.Expr>();
      var boxed_func_args = new List<Bpl.Expr>();

      var idGen = f.IdGenerator.NestedFreshIdGenerator("$fh$");
      foreach (var fm in f.Ins) {
        string fm_name = idGen.FreshId("x#");
        // Box and its [Unbox]args
        var fe = BplBoundVar(fm_name, Predef.BoxType, bvars);
        lhs_args.Add(fe);
        var be = UnboxUnlessInherentlyBoxed(fe, fm.Type);
        rhs_args.Add(be);

        rhs_dict[fm] = new BoogieWrapper(be, fm.Type);
        // args and its [Box]args
        var arg = BplBoundVar(fm_name, TrType(fm.Type), func_vars);
        func_args.Add(arg);
        var boxed = BoxIfNotNormallyBoxed(arg.tok, arg, fm.Type);
        boxed_func_args.Add(boxed);
      }

      var handleVars = new List<Bpl.Variable>(vars);
      var h = BplBoundVar("$heap", Predef.HeapType, vars);

      int arity = f.Ins.Count;
      // With domain tags (issue 374), F#Handle's domain is F's.  The selectors of a declared
      // function's handle stay unguarded: F is constrained only by axioms that hold inside its
      // domain, so F's values outside it are free.  The .requires and .reads members of an
      // arrow type are the selectors themselves, which are constrained at every box, so their
      // handles' selectors hold only inside the domain.
      Func<Bpl.Expr, Bpl.Expr> InDomain = FunctionDomainTags && f.EnclosingClass is ArrowTypeDecl
        ? body => BplImp(FunctionHandleDomainGuard(f, lhs_args), body)
        : body => body;
      if (FunctionDomainTags) {
        AddFunctionHandleDomainAxiom(f, FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args))),
          handleVars, bvars, lhs_args);
      }

      {
        // Apply(Ty.., F#Handle( Ty1, ..., TyN, Layer, self), Heap, arg1, ..., argN)
        //   = [Box] F(Ty1, .., TyN, Layer, Heap, self, [Unbox] arg1, .., [Unbox] argN)

        var fhandle = FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args)));
        var lhs = FunctionCall(f.Origin, Apply(arity), TrType(f.ResultType),
          Concat(tyargs, Cons(h, Cons(fhandle, lhs_args))));
        var args_h = f.ReadsHeap ? Snoc(SnocPrevH(args), h) : args;
        var rhs = FunctionCall(f.Origin, f.FullSanitizedName, TrType(f.ResultType), Concat(SnocSelf(args_h), rhs_args));
        var rhs_boxed = BoxIfNotNormallyBoxed(rhs.tok, rhs, f.ResultType);

        AddOtherDefinition(GetOrCreateFunction(f), (new Axiom(f.Origin,
          BplForall(Concat(vars, bvars), BplTrigger(lhs), InDomain(Bpl.Expr.Eq(lhs, rhs_boxed))))));
      }

      {
        // As a first approximation, the following axiom is of the form:
        // Requires(Ty.., F#Handle( Ty1, ..., TyN, Layer, reveal, self), Heap, arg1, ..., argN)
        //   = F#Requires(Ty1, .., TyN, Layer, Heap, self, [Unbox] arg1, .., [Unbox] argN)
        // However, .reads ands .requires functions require special attention.
        // To understand the rationale for these axioms, refer to the section on arrow types of the reference manual.
        // The requires clause of the .requires function is simply true.
        // The requires clause of the .reads function checks that the precondition of the receiving function holds.

        var fhandle = FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args)));
        var lhs = FunctionCall(f.Origin, Requires(arity), Bpl.Type.Bool, Concat(tyargs, Cons(h, Cons(fhandle, lhs_args))));
        Bpl.Expr rhs;
        if (f.EnclosingClass is ArrowTypeDecl && f.Name == "requires") {
          AddOtherDefinition(GetOrCreateFunction(f), new Axiom(f.Origin,
              BplForall(Concat(vars, bvars), BplTrigger(lhs), InDomain(Bpl.Expr.Eq(lhs, Bpl.Expr.True)))));
        } else if (f.EnclosingClass is ArrowTypeDecl && f.Name == "reads") {
          var args_h = f.ReadsHeap ? Snoc(SnocPrevH(argsRequires), h) : argsRequires;
          var pre = FunctionCall(f.Origin, Requires(arity), Bpl.Type.Bool, Concat(SnocSelf(args_h), lhs_args));
          AddOtherDefinition(GetOrCreateFunction(f), (new Axiom(f.Origin,
            BplForall(Concat(vars, bvars), BplTrigger(lhs), InDomain(Bpl.Expr.Eq(lhs, pre))))));
        } else {
          var args_h = f.ReadsHeap ? Snoc(SnocPrevH(argsRequires), h) : argsRequires;
          rhs = FunctionCall(f.Origin, RequiresName(f), Bpl.Type.Bool, Concat(SnocSelf(args_h), rhs_args));
          AddOtherDefinition(GetOrCreateFunction(f), new Axiom(f.Origin,
            BplForall(Concat(vars, bvars), BplTrigger(lhs), InDomain(Bpl.Expr.Eq(lhs, rhs)))));
          if (GuardsNullaryCanCall(Concat(SnocSelf(args_h), rhs_args))) {
            // axiom (forall .. :: { Requires0(.., F#Handle(..), $heap) } F#requires() ==> F#canCall());
            var canCall = FunctionCall(f.Origin, f.FullSanitizedName + "#canCall", Bpl.Type.Bool);
            AddOtherDefinition(GetOrCreateFunction(f), new Axiom(f.Origin,
              BplForall(Concat(vars, bvars), BplTrigger(lhs), Bpl.Expr.Imp(rhs, canCall)),
              "#requires ==> #canCall for " + f.FullSanitizedName));
          }
        }


      }

      {
        // As a first approximation, the following axiom is of the form:
        // Reads(Ty.., F#Handle( Ty1, ..., TyN, Layer, self), Heap, arg1, ..., argN)
        //   =  $Frame_F(args...)
        // However, .reads ands .requires functions require special attention.
        // To understand the rationale for these axioms, refer to the section on arrow types of the reference manual.
        // In both cases, the precondition of the receiving function must be checked before its reads clause can
        // be referred to.

        var fhandle = FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args)));
        Bpl.Expr lhs_inner = FunctionCall(f.Origin, Reads(arity), TrType(program.SystemModuleManager.ObjectSetType()), Concat(tyargs, Cons(h, Cons(fhandle, lhs_args))));

        Bpl.Expr bx; var bxVar = BplBoundVar("$bx", Predef.BoxType, out bx);
        Bpl.Expr unboxBx = FunctionCall(f.Origin, BuiltinFunction.Unbox, Predef.RefType, bx);
        Bpl.Expr lhs = IsSetMember(f.Origin, lhs_inner, bx, true);

        var et = handlePrevHeap == null
          ? new ExpressionTranslator(this, Predef, h, f)
          : new ExpressionTranslator(this, Predef, h, handlePrevHeap, f);
        // A finite footprint contains the canonical box of each selected reference, not every box
        // whose reference unboxing happens to select it.  The guard applies to each frame component
        // that selects through unboxing; a component that is an actual finite set contributes exactly
        // its own members (issue 572: f.requires reads exactly what f reads).
        var rhs = InRWClause_Aux(f.Origin, unboxBx, bx, null, f.Reads.Expressions, false, et, selfExpr, rhs_dict,
            materializeFiniteSets: true, canonicalBoxGuard: MkIsBox(bx, program.SystemModuleManager.ObjectQ()));

        Bpl.Expr available = FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, h);
        if (handlePrevHeap != null) {
          available = BplAnd(available, BplAnd(
            FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, handlePrevHeap),
            HeapSucc(handlePrevHeap, h)));
        }
        foreach (var typeBoundAxiom in TypeBoundAxioms(f.Origin, GetTypeParams(f))) {
          available = BplAnd(available, typeBoundAxiom);
        }
        if (selfExpr != null) {
          var self = et.TrExpr(selfExpr);
          var receiverType = ModuleResolver.GetReceiverType(f.Origin, f);
          var receiverWhere = f.EnclosingClass is ArrowTypeDecl
            ? GetWhereClause(f.Origin, self, receiverType, et, NOALLOC)
            : BplAnd(ReceiverNotNull(self),
              (handlePrevHeap == null ? et : et.Old).GoodRef(f.Origin, self, receiverType));
          if (receiverWhere != null) {
            available = BplAnd(available, receiverWhere);
          }
        }
        for (var i = 0; i < f.Ins.Count; i++) {
          var formal = f.Ins[i];
          available = BplAnd(available, MkIsBox(lhs_args[i], formal.Type));
          // Match the source function's parameter availability discipline. Ordinary formals are
          // checked without allocation; old/new formals of two-state functions use their own heap.
          if (handlePrevHeap != null) {
            available = BplAnd(available,
              MkIsAllocBox(lhs_args[i], formal.Type, formal.IsOld ? handlePrevHeap : h));
          }
        }
        var requiresArgs = f.ReadsHeap ? Snoc(SnocPrevH(argsRequires), h) : argsRequires;
        var precondition = f.EnclosingClass is ArrowTypeDecl
          ? FunctionCall(f.Origin, Requires(arity), Bpl.Type.Bool, Concat(SnocSelf(requiresArgs), lhs_args))
          : FunctionCall(f.Origin, RequiresName(f), Bpl.Type.Bool, Concat(SnocSelf(requiresArgs), rhs_args));
        // .reads checks the receiving function's precondition; it does not first call that function.
        // In particular, do not require its #canCall predicate here. An effect-free arrow's .reads
        // is total, including at inputs where the function itself cannot be called.
        if (f.Reads.Expressions.Count != 0) {
          available = BplAnd(available, precondition);
        }

        var readsSubstituter = new Substituter(selfExpr, rhs_dict, new Dictionary<TypeParameter, Type>());
        var reads = f.Reads.Expressions.ConvertAll(readsSubstituter.SubstFrameExpr);
        Bpl.Expr readsFacts = Bpl.Expr.True;
        foreach (var frame in reads) {
          readsFacts = BplAnd(readsFacts, et.CanCallAssumption(frame.E));
        }
        var finiteSupport = et.FiniteReadsSupport(reads);
        if (readsFacts is not Bpl.LiteralExpr { IsTrue: true }) {
          sink.AddTopLevelDeclaration(new Axiom(f.Origin,
            BplForall(Concat(vars, bvars), BplTrigger(lhs_inner), BplImp(available, readsFacts))));
        }
        if (!LeavesReadsSetOpen(f.Reads.Expressions)) {
          sink.AddTopLevelDeclaration(new Axiom(f.Origin,
            BplForall(Cons(bxVar, Concat(vars, bvars)), BplTrigger(lhs),
              BplImp(BplAnd(available, finiteSupport), Bpl.Expr.Eq(lhs, rhs)))));
        }
      }

      {
        // F(Ty1, .., TyN, Layer, Heap, self, arg1, .., argN)
        // = [Unbox]Apply1(Ty.., F#Handle( Ty1, ..., TyN, Layer, self), Heap, [Box]arg1, ..., [Box]argN)

        var fhandle = FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args)));
        var args_h = f.ReadsHeap ? Snoc(SnocPrevH(args), h) : args;
        var lhs = FunctionCall(f.Origin, f.FullSanitizedName, TrType(f.ResultType), Concat(SnocSelf(args_h), func_args));
        var rhs = FunctionCall(f.Origin, Apply(arity), TrType(f.ResultType), Concat(tyargs, Cons(h, Cons(fhandle, boxed_func_args))));
        var rhs_unboxed = UnboxUnlessInherentlyBoxed(rhs, f.ResultType);
        var tr = BplTriggerHeap(this, f.Origin, lhs, f.ReadsHeap ? null : h);

        AddOtherDefinition(GetOrCreateFunction(f), (new Axiom(f.Origin,
          BplForall(Concat(vars, func_vars), tr, FunctionDomainTags && f.EnclosingClass is ArrowTypeDecl
            ? BplImp(FunctionHandleDomainGuard(f, boxed_func_args), Bpl.Expr.Eq(lhs, rhs_unboxed))
            : Bpl.Expr.Eq(lhs, rhs_unboxed)))));
      }

      {
        // IsGoodHeap(Heap) && [IsAlloc(self, C, Heap)] && [(prevHeap == Heap || HeapSucc(prevHeap, Heap))]
        //   ==> IsAlloc(F#Handle(Ty1, .., TyN, Layer, [prevHeap,] [self]), Tclass._System.___hFuncN(..), Heap)
        // A handle is allocated in a heap in which what it captures is allocated: its receiver, and for a
        // two-state function its previous heap, which the heap must be or succeed.  The arrow allocation
        // axiom is an implication, from an allocated function value to its reads set and results
        // (erniecohen/dafny#132), so this is how a handle is known to be allocated.
        var fhandle = FunctionCall(f.Origin, name, Predef.HandleType, SnocSelf(SnocPrevH(args)));
        var allocated = MkIsAlloc(fhandle, ClassTyCon(program.SystemModuleManager.ArrowTypeDecls[arity], tyargs), h);
        Bpl.Expr captured = FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, h);
        if (selfVar != null) {
          captured = BplAnd(captured, MkIsAlloc(selfVar, UserDefinedType.FromTopLevelDecl(f.Origin, f.EnclosingClass), h));
        }
        if (prevHeapVar != null) {
          captured = BplAnd(captured, BplOr(Bpl.Expr.Eq(prevHeapVar, h), HeapSucc(prevHeapVar, h)));
        }
        AddOtherDefinition(GetOrCreateFunction(f), new Axiom(f.Origin,
          BplForall(vars, BplTrigger(allocated), BplImp(captured, allocated))));
      }
    }
    return name;
  }


  /// <summary>
  /// Whether nothing is stated about the members of the reads set of a function value with this reads clause, because
  /// the clause contains "*".
  ///
  /// "reads *" permits a function to read every allocated object.  The reads set of its value must not be defined as the
  /// set of all allocated objects: that set grows with every allocation, whereas by the frame axioms of function values
  /// a reads set, and the value of every function with a clause such as "reads f.reads(x)", stays the same until the
  /// state of a member changes.  In the intended model the set consists of the objects that the evaluation reads, which
  /// obeys those axioms.  That its members are allocated follows from the arrow allocation axiom, wherever the function
  /// value and its arguments are allocated.
  ///
  /// The hidden --legacy-wildcard-reads defines the set as all allocated objects.
  /// </summary>
  private bool LeavesReadsSetOpen(List<FrameExpression> reads) {
    return !options.Get(CommonOptionBag.LegacyWildcardReads) && reads.Exists(frame => frame.E is WildcardExpr);
  }

  private readonly HashSet<int> openReadsArities = [];

  /// <summary>
  /// The reads map of a lambda whose reads set LeavesReadsSetOpen leaves open: an uninterpreted function of the lambda's
  /// application and precondition maps, which determine what its evaluation reads.
  /// </summary>
  private Bpl.Expr OpenReadsMap(IOrigin tok, int arity, Bpl.Expr applyMap, Bpl.Expr requiresMap) {
    var name = "$OpenReads" + arity;
    var mapArguments = Cons(Predef.HeapType, Map(Enumerable.Range(0, arity), _ => (Bpl.Type)Predef.BoxType));
    var readsType = new Bpl.MapType(Token.NoToken, [], mapArguments, Predef.SetType);
    if (openReadsArities.Add(arity)) {
      sink.AddTopLevelDeclaration(new Bpl.Function(Token.NoToken, name, [
        BplFormalVar(null, new Bpl.MapType(Token.NoToken, [], mapArguments, Predef.BoxType), true),
        BplFormalVar(null, new Bpl.MapType(Token.NoToken, [], mapArguments, Bpl.Type.Bool), true)
      ], BplFormalVar(null, readsType, false)));
    }
    return FunctionCall(tok, name, readsType, applyMap, requiresMap);
  }

  /// <summary>
  /// Generates:
  ///   axiom (forall s, h0: HeapType, h1: HeapType, formals... ::
  ///        { IsHeapAnchor(h0), HeapSucc(h0,h1), F(s,h1,formals) }
  ///        heaps are well-formed and [formals are allocated AND]
  ///        IsHeapAnchor(h0) AND HeapSucc(h0,h1)
  ///        AND
  ///        (forall o: ref, f: Field ::
  ///            o != null [AND h0[o,alloc] AND]  // note that HeapSucc(h0,h1) && h0[o,alloc] ==> h1[o,alloc]
  ///            o in reads clause of formals in h0
  ///            IMPLIES h0[o,f] == h1[o,f])
  ///        IMPLIES
  ///        F(s,h0,formals) == F(s,h1,formals)
  ///      );
  /// Expressions in [...] are omitted if
  ///   - /allocated:0, or
  ///   - /allocated:1, or
  ///   - /allocated:3, except if "reads" clause is "*" of if the function is a two-state function;
  /// see comments in AddArrowTypeAxioms
  /// If the "reads" clause is "*", the formals must be allocated in h0, and for a two-state function the previous heap
  /// must be h0 or precede it.  Otherwise F#canCall in either heap, or well-formed formals in either heap, suffice.
  /// Also, with /allocated:3, the frame axiom is omitted altogether if the (one-state) function has an
  /// empty "reads" clause (because then the function doesn't take a heap argument at all).
  /// </summary>
  void AddFrameAxiom(Function f) {
    Contract.Requires(f != null);
    Contract.Requires(sink != null && Predef != null);

    var comment = "frame axiom for " + f.FullSanitizedName;
    // This is the general case
    Bpl.Expr prevH = null;
    Bpl.BoundVariable prevHVar = null;
    Bpl.Expr reveal = null;
    Bpl.BoundVariable revealVar = null;
    if (f.IsOpaque || f.IsMadeImplicitlyOpaque(options)) {
      revealVar = BplBoundVar("$reveal", Bpl.Type.Bool, out reveal);
    }
    if (f is TwoStateFunction) {
      // The previous-heap argument is the same for both function arguments.  That is,
      // the frame axiom says nothing about functions invoked with different previous heaps.
      prevHVar = BplBoundVar("$prevHeap", Predef.HeapType, out prevH);
    }
    Bpl.Expr h0; var h0Var = BplBoundVar("$h0", Predef.HeapType, out h0);
    Bpl.Expr h1; var h1Var = BplBoundVar("$h1", Predef.HeapType, out h1);

    var etran0 = new ExpressionTranslator(this, Predef, h0, f);
    var etran1 = new ExpressionTranslator(this, Predef, h1, f);

    Bpl.Expr wellFormed = BplAnd(
      FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etran0.HeapExpr),
      FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, etran1.HeapExpr));

    Bpl.Expr o; var oVar = BplBoundVar("$o", Predef.RefType, out o);
    Bpl.Expr field; var fieldVar = BplBoundVar("$f", Predef.FieldName(f.Origin), out field);
    Bpl.Expr oNotNull = Bpl.Expr.Neq(o, Predef.Null);
    Bpl.Expr oNotNullAlloced = oNotNull;
    Bpl.Expr unchanged = Bpl.Expr.Eq(ReadHeap(f.Origin, h0, o, field), ReadHeap(f.Origin, h1, o, field));

    Bpl.Expr h0IsHeapAnchor = FunctionCall(h0.tok, BuiltinFunction.IsHeapAnchor, null, h0);
    Bpl.Expr heapSucc = HeapSucc(h0, h1);
    Bpl.Expr r0 = InRWClause(f.Origin, o, field, f.Reads.Expressions, etran0, null, null);
    Bpl.Expr q0 = new Bpl.ForallExpr(f.Origin, [], [oVar, fieldVar],
      BplImp(BplAnd(oNotNullAlloced, r0), unchanged));

    List<Bpl.Expr> tyexprs;
    var bvars = MkTyParamBinders(GetTypeParams(f), out tyexprs);
    var f0args = new List<Bpl.Expr>(tyexprs);
    var f1args = new List<Bpl.Expr>(tyexprs);
    var f0argsCanCall = new List<Bpl.Expr>(tyexprs);
    var f1argsCanCall = new List<Bpl.Expr>(tyexprs);
    if (f.IsFuelAware()) {
      Bpl.Expr s; var sV = BplBoundVar("$ly", Predef.LayerType, out s);
      bvars.Add(sV);
      f0args.Add(s); f1args.Add(s);  // but don't add to f0argsCanCall or f1argsCanCall
    }

    if (reveal != null) {
      bvars.Add(revealVar);
      f0args.Add(reveal); f1args.Add(reveal);
    }

    if (prevH != null) {
      bvars.Add(prevHVar);
      f0args.Add(prevH); f1args.Add(prevH); f0argsCanCall.Add(prevH); f1argsCanCall.Add(prevH);
    }
    bvars.Add(h0Var); bvars.Add(h1Var);
    f0args.Add(h0); f1args.Add(h1); f0argsCanCall.Add(h0); f1argsCanCall.Add(h1);

    var readsEverything = f.Reads.Expressions.Exists(fe => fe.E is WildcardExpr);
    var useAlloc = readsEverything ? ISALLOC : NOALLOC;
    if (!f.IsStatic) {
      Bpl.Expr th; var thVar = BplBoundVar("this", TrReceiverType(f), out th);
      bvars.Add(thVar);
      f0args.Add(th); f1args.Add(th); f0argsCanCall.Add(th); f1argsCanCall.Add(th);

      Type thisType = ModuleResolver.GetReceiverType(f.Origin, f);
      Bpl.Expr wh = BplAnd(ReceiverNotNull(th), GetWhereClause(f.Origin, th, thisType, etran0, useAlloc));
      wellFormed = BplAnd(wellFormed, wh);
    }

    // (formalsAreWellFormed[h0] || canCallF(h0,...)) && (formalsAreWellFormed[h1] || canCallF(h1,...))
    Bpl.Expr fwf0 = Bpl.Expr.True;
    Bpl.Expr fwf1 = Bpl.Expr.True;
    foreach (Formal p in f.Ins) {
      Bpl.BoundVariable bv = new Bpl.BoundVariable(p.Origin, new Bpl.TypedIdent(p.Origin, p.AssignUniqueName(f.IdGenerator), TrType(p.Type)));
      bvars.Add(bv);
      Bpl.Expr formal = new Bpl.IdentifierExpr(p.Origin, bv);
      f0args.Add(formal); f1args.Add(formal); f0argsCanCall.Add(formal); f1argsCanCall.Add(formal);
      Bpl.Expr wh = GetWhereClause(p.Origin, formal, p.Type, etran0, useAlloc);
      if (wh != null) {
        fwf0 = BplAnd(fwf0, wh);
      }
      wh = GetWhereClause(p.Origin, formal, p.Type, etran1, useAlloc);
      if (wh != null) {
        fwf1 = BplAnd(fwf1, wh);
      }
    }
    var canCall = new Bpl.FunctionCall(new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName + "#canCall", Bpl.Type.Bool));
    var f0canCall = new Bpl.NAryExpr(f.Origin, canCall, f0argsCanCall);
    var f1canCall = new Bpl.NAryExpr(f.Origin, canCall, f1argsCanCall);
    if (readsEverything && !options.Get(CommonOptionBag.LegacyWildcardReads)) {
      // "reads *" stands for the objects allocated in h0, so the frame says nothing about any other object.  All that
      // the function reads is allocated in h0 only if its arguments are and, for a two-state function, if the previous
      // heap is h0 or precedes it.  These premises are about h0 alone: with $HeapSucc(h0, h1) they imply the same for
      // h1, whereas the premises for h1 say nothing about h0.  Nor is F#canCall(h0, ..) enough: it also follows from
      // F#requires(h0, ..), which is defined for arguments that are not allocated.
      if (prevH != null) {
        wellFormed = BplAnd(wellFormed, BplAnd(
          FunctionCall(f.Origin, BuiltinFunction.IsGoodHeap, null, prevH), HeapSameOrSucc(prevH, h0)));
      }
      wellFormed = BplAnd(wellFormed, fwf0);
    } else {
      wellFormed = BplAnd(wellFormed, Bpl.Expr.Or(
        BplOr(f0canCall, fwf0),
        BplOr(f1canCall, fwf1)));
    }
    /*
    JA: I conjecture that we don't need fwf0 or fwf1 here. But, we
        will need both can calls,
        i.e.,
        wellFormed = BplAnd(wellFormed, BplOr(f0canCall, f1canCall))
    */
    /*
    DR: I conjecture that this should be enough,
        as the requires is preserved when the frame is:

    wellFormed = BplAnd(wellFormed,
      BplOr(new Bpl.NAryExpr(f.Tok, canCall, f0argsCanCall), fwf0));
    */

    if (!options.Get(CommonOptionBag.LegacyHeapAssumptions) && f.Reads.Expressions.Exists(fe => UsesHeap(fe.E))) {
      // A "reads" clause that depends on the heap says what the function reads only where the precondition holds.
      // For other arguments, two heaps can agree on it and not agree on what it stands for in the second one.
      var preconditionEtran = prevH == null ? etran0 : new ExpressionTranslator(this, Predef, h0, prevH, f);
      foreach (var req in ConjunctsOf(f.Req)) {
        wellFormed = BplAnd(wellFormed, preconditionEtran.TrExpr(req.E));
      }
    }

    var fn = new Bpl.FunctionCall(new Bpl.IdentifierExpr(f.Origin, f.FullSanitizedName, TrType(f.ResultType)));
    var F0 = new Bpl.NAryExpr(f.Origin, fn, f0args);
    var F1 = new Bpl.NAryExpr(f.Origin, fn, f1args);
    var eq = BplAnd(Bpl.Expr.Eq(F0, F1), Bpl.Expr.Eq(f0canCall, f1canCall));
    var tr = new Bpl.Trigger(f.Origin, true, new List<Bpl.Expr> { h0IsHeapAnchor, heapSucc, F1 });

    var ax = new Bpl.ForallExpr(f.Origin, [], bvars, null, tr,
      BplImp(BplAnd(wellFormed, BplAnd(h0IsHeapAnchor, heapSucc)),
      BplImp(q0, eq)));
    sink.AddTopLevelDeclaration(new Bpl.Axiom(f.Origin, ax, comment));
  }
}
