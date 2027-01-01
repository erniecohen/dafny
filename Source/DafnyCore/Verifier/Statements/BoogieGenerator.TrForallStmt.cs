using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using Microsoft.Boogie;
using Bpl = Microsoft.Boogie;
using PODesc = Microsoft.Dafny.ProofObligationDescription;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {


  private void TrForallStmt(BoogieStmtListBuilder builder, Variables locals, ExpressionTranslator etran,
    ForallStmt forallStmt) {
    this.fuelContext = FuelSetting.ExpandFuelContext(forallStmt.Attributes, forallStmt.Origin, this.fuelContext, this.reporter);

    CurrentIdGenerator.Push();
    if (forallStmt.Kind == ForallStmt.BodyKind.Assign) {
      AddComment(builder, forallStmt, "forall statement (assign)");
      Contract.Assert(forallStmt.Ens.Count == 0);
      if (forallStmt.BoundVars.Count == 0) {
        TrStmt(forallStmt.Body, builder, locals, etran);
      } else {
        var s0 = (SingleAssignStmt)forallStmt.S0;
        var definedness = new BoogieStmtListBuilder(this, options, builder.Context);
        var updater = new BoogieStmtListBuilder(this, options, builder.Context);
        DefineFuelConstant(forallStmt.Origin, forallStmt.Attributes, definedness, etran);
        TrForallAssign(forallStmt, s0, definedness, updater, locals, etran);
        // All done, so put the two pieces together
        builder.Add(new Bpl.IfCmd(forallStmt.Origin, null, definedness.Collect(forallStmt.Origin), null, updater.Collect(forallStmt.Origin)));
        builder.AddCaptureState(forallStmt);
      }

    } else if (forallStmt.Kind == ForallStmt.BodyKind.Call) {
      AddComment(builder, forallStmt, "forall statement (call)");
      Contract.Assert(forallStmt.Ens.Count == 0);
      if (forallStmt.BoundVars.Count == 0) {
        Contract.Assert(LiteralExpr.IsTrue(forallStmt.Range));  // follows from the invariant of ForallStmt
        TrStmt(forallStmt.Body, builder, locals, etran);
      } else {
        var s0 = (CallStmt)forallStmt.S0;
        if (Attributes.Contains(forallStmt.Attributes, "_trustWellformed")) {
          // This is the generated limit-ordinal case of a prefix lemma: recursive calls of the prefix lemma for
          // every smaller ordinal and all values of the other parameters.  Nothing checks these calls, so
          // under --modular-termination they are limited here to the instances that the lemma's global bound
          // allows (https://github.com/erniecohen/dafny/issues/460).
          ExpressionConverter withinGlobalBound = null;
          if (s0.Method == codeContext) {
            var instance = new Dictionary<IVariable, Expression>();
            for (var i = 0; i < s0.Method.Ins.Count; i++) {
              instance.Add(s0.Method.Ins[i], s0.Args[i]);
            }
            withinGlobalBound = RecursiveInstanceWithinGlobalBound(s0.Method, null, instance);
          }
          TrForallStmtCall(forallStmt.Origin, forallStmt.BoundVars, forallStmt.Bounds, forallStmt.Range, withinGlobalBound,
            forallStmt.EffectiveEnsuresClauses, null, s0, null, builder, locals, etran);
        } else {
          var definedness = new BoogieStmtListBuilder(this, options, builder.Context);
          DefineFuelConstant(forallStmt.Origin, forallStmt.Attributes, definedness, etran);
          var exporter = new BoogieStmtListBuilder(this, options, builder.Context);
          TrForallStmtCall(forallStmt.Origin, forallStmt.BoundVars, forallStmt.Bounds, forallStmt.Range, null,
            forallStmt.EffectiveEnsuresClauses, null, s0, definedness, exporter, locals, etran);
          // All done, so put the two pieces together
          builder.Add(new Bpl.IfCmd(forallStmt.Origin, null, definedness.Collect(forallStmt.Origin), null, exporter.Collect(forallStmt.Origin)));
        }
        builder.AddCaptureState(forallStmt);
      }

    } else if (forallStmt.Kind == ForallStmt.BodyKind.Proof) {
      AddComment(builder, forallStmt, "forall statement (proof)");
      var definedness = new BoogieStmtListBuilder(this, options, builder.Context);
      var exporter = new BoogieStmtListBuilder(this, options, builder.Context);
      DefineFuelConstant(forallStmt.Origin, forallStmt.Attributes, definedness, etran);
      TrForallProof(forallStmt, definedness, exporter, locals, etran);
      // All done, so put the two pieces together
      builder.Add(new Bpl.IfCmd(forallStmt.Origin, null, definedness.Collect(forallStmt.Origin), null, exporter.Collect(forallStmt.Origin)));
      builder.AddCaptureState(forallStmt);

    } else {
      Contract.Assert(false);  // unexpected kind
    }
    CurrentIdGenerator.Pop();
    this.fuelContext = FuelSetting.PopFuelContext();
  }


  void TrForallStmtCall(IOrigin tok, List<BoundVar> boundVars, List<BoundedPool> bounds,
    Expression range, ExpressionConverter additionalRange, List<Expression> forallExpressions, List<List<Expression>> triggers, CallStmt s0,
    BoogieStmtListBuilder definedness, BoogieStmtListBuilder exporter, Variables locals, ExpressionTranslator etran,
    bool includeCanCalls = true) {
    Contract.Requires(tok != null);
    Contract.Requires(boundVars != null);
    Contract.Requires(bounds != null);
    Contract.Requires(range != null);
    // additionalRange is allowed to be null
    Contract.Requires(forallExpressions == null || triggers == null || triggers.Count == 0);
    Contract.Requires(s0 != null);
    // definedness is allowed to be null
    Contract.Requires(exporter != null);
    Contract.Requires(locals != null);
    Contract.Requires(etran != null);

    // Translate:
    //   forall (x,y | Range(x,y)) {
    //     E(x,y) . M( Args(x,y) );
    //   }
    // as:
    //   if (*) {
    //     var x,y;
    //     havoc x,y;
    //     CheckWellformed( Range );
    //     assume Range(x,y);
    //     assume additionalRange;
    //     Tr( Call );
    //     assume false;
    //   } else {
    //     initHeap := $Heap;
    //     advance $Heap;
    //     assume (forall x,y :: (Range(x,y) && additionalRange)[INIT] &&
    //                           ==> Post[old($Heap) := initHeap]( E(x,y)[INIT], Args(x,y)[INIT] ));
    //   }
    // where Post(this,args) is the postcondition of method M and
    // INIT is the substitution [old($Heap),$Heap := old($Heap),initHeap].
    // Inside an "old" expression, the heap is old($Heap), which the call (of a lemma) does not advance.
    //
    // "old" has two meanings here. In Post, it is the previous state of the call: initHeap for a method or a
    // one-state lemma, and for a two-state lemma the state in which the call M@L says it is, or else old($Heap).
    // In E and Args, it is the "old" of the caller. The range of the exported fact also says that x,y are
    // allocated, as the check of the call assumes (https://github.com/erniecohen/dafny/issues/813 and 814).

    if (definedness != null) {
      if (boundVars.Count != 0) {
        // Note, it would be nicer (and arguably more appropriate) to do a SetupBoundVarsAsLocals
        // here (rather than a TrBoundVariables).  However, there is currently no way to apply
        // a substMap to a statement (in particular, to s.Body), so that doesn't work here.
        List<bool> freeOfAlloc = BoundedPool.HasBounds(bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
        List<Variable> bvars = [];
        var ante = etran.TrBoundVariables(boundVars, bvars, locals, freeOfAlloc);
        var havocIds = new List<Bpl.IdentifierExpr>();
        foreach (Bpl.Variable bv in bvars) {
          havocIds.Add(new Bpl.IdentifierExpr(tok, bv));
        }
        definedness.Add(new Bpl.HavocCmd(tok, havocIds));
        definedness.Add(TrAssumeCmd(tok, ante));
      }
      TrStmt_CheckWellformed(range, definedness, locals, etran, false);
      definedness.Add(TrAssumeCmd(range.Origin, etran.TrExpr(range)));
      if (additionalRange != null) {
        var es = additionalRange(new Dictionary<IVariable, Expression>(), etran);
        definedness.Add(TrAssumeCmd(es.tok, es));
      }

      TrStmt(s0, definedness, locals, etran);

      definedness.Add(TrAssumeCmd(tok, Bpl.Expr.False));
    }

    // Now for the other branch, where the postcondition of the call is exported.
    {
      var initHeapVar = new Bpl.LocalVariable(tok, new Bpl.TypedIdent(tok, CurrentIdGenerator.FreshId("$initHeapForallStmt#"), Predef.HeapType));
      locals.Add(initHeapVar);
      var initHeap = new Bpl.IdentifierExpr(tok, initHeapVar);
      var initEtran = new ExpressionTranslator(this, Predef, initHeap, etran.Old.HeapExpr, etran.scope);
      // initHeap := $Heap;
      exporter.Add(Bpl.Cmd.SimpleAssign(tok, initHeap, etran.HeapExpr));
      Contract.Assert(s0.Method.Mod.Expressions.Count == 0);  // checked by the resolver
      if (etran.HeapExpr is Bpl.IdentifierExpr heapIdExpr) {
        // advance $Heap;
        exporter.Add(new Bpl.HavocCmd(tok, [heapIdExpr]));
        foreach (BoilerplateTriple tri in GetTwoStateBoilerplate(tok, [], s0.IsGhost, s0.Method.AllowsAllocation, initEtran, etran, initEtran)) {
          if (tri.IsFree) {
            exporter.Add(TrAssumeCmd(tok, tri.Expr));
          }
        }
        if (codeContext is IteratorDecl) {
          var iter = (IteratorDecl)codeContext;
          RecordNewObjectsIn_New(tok, iter, initHeap, heapIdExpr, exporter, locals, etran);
        }
      }

      // Note, in the following, we need to do a bit of a song and dance.  The actual arguments of the
      // call should be translated using "initEtran", whereas the method postcondition should be translated
      // using "callEtran".  To accomplish this, we translate the arguments and then tuck the resulting
      // Boogie expressions into BoogieExprWrappers that are used in the DafnyExpr-to-DafnyExpr substitution.
      var bvars = new List<Variable>();
      Dictionary<IVariable, Expression> substMap;
      var argsSubstMap = new Dictionary<IVariable, Expression>();  // maps formal arguments to actuals
      Contract.Assert(s0.Method.Ins.Count == s0.Args.Count);
      var legacyConclusions = options.Get(CommonOptionBag.LegacyForallCallConclusions);
      var callOldHeap = !legacyConclusions && s0.Method is TwoStateLemma
        ? etran.OldAt(s0.MethodSelect.AtLabel).HeapExpr : initHeap;
      var callEtran = new ExpressionTranslator(this, Predef, etran.HeapExpr, callOldHeap, etran.scope);
      // A method that may allocate also has two states: its arguments are evaluated in the first one.
      var translateArgumentsFirst = !legacyConclusions &&
        (s0.Method.AllowsAllocation || s0.Method.Ens.Any(ens => MentionsPreviousState(ens.E)));
      var declaredBoundVars = boundVars;
      Bpl.Expr anteCanCalls, ante;
      Bpl.Expr typeAndAdditionalAntecedents;
      Bpl.Expr post = Bpl.Expr.True;
      Bpl.Trigger tr;
      if (forallExpressions != null) {
        // translate based on the forallExpressions since the triggers are computed based on it already.
        QuantifierExpr expr = (QuantifierExpr)forallExpressions[0];
        while (expr.SplitQuantifier != null && expr.SplitQuantifierExpression is QuantifierExpr quantifierExpr) {
          expr = quantifierExpr;
        }
        boundVars = expr.BoundVars;
        if (translateArgumentsFirst && !declaredBoundVars.All(boundVars.Contains)) {
          // Trigger selection replaced the bound variables, but the arguments of the call mention the declared ones.
          expr = (QuantifierExpr)forallExpressions[0];
          boundVars = declaredBoundVars;
        }
        typeAndAdditionalAntecedents = initEtran.TrBoundVariablesRename(boundVars, bvars, out substMap);
        if (!legacyConclusions) {
          typeAndAdditionalAntecedents = BplAnd(typeAndAdditionalAntecedents,
            ForallCallAllocation(boundVars, declaredBoundVars, bounds, substMap, initEtran));
        }
        if (additionalRange != null) {
          typeAndAdditionalAntecedents = BplAnd(typeAndAdditionalAntecedents, additionalRange(substMap, initEtran));
        }
        tr = TrTrigger(callEtran, expr.Attributes, expr.Origin, bvars, substMap, s0.MethodSelect.TypeArgumentSubstitutionsWithParents());

        // The can-call facts are justified for the quantifier in the program, not for what trigger selection made of it.
        var source = initEtran.SourceToUseForCanCalls(expr)?.Map(part => Substitute(part, null, substMap));
        var p = Substitute(expr.Range, null, substMap);
        anteCanCalls = source == null ? initEtran.CanCallAssumptionForVerification(p)
          : source.Range == null ? Bpl.Expr.True
          : initEtran.CanCallAssumptionForVerification(source.Range);
        if (source is { Definitions: not null }) {
          anteCanCalls = BplImp(initEtran.TrExpr(source.Definitions), anteCanCalls);
        }
        ante = initEtran.TrExpr(p);
        if (translateArgumentsFirst) {
          // expr.Term has the arguments of the call in place of the formals, also inside the "old" expressions of
          // the postcondition. So it cannot tell the caller's states from those of the call.
          TranslatePostcondition(substMap, true);
        } else {
          // The postcondition does not mention the previous state, so every "old" in the term is the caller's.
          var termEtran = legacyConclusions ? callEtran
            : new ExpressionTranslator(this, Predef, etran.HeapExpr, etran.Old.HeapExpr, etran.scope);
          p = Substitute(expr.Term, null, substMap);
          post = BplAnd(post, termEtran.CanCallAssumptionForVerification(source == null ? p : source.Term));
          post = BplAnd(post, termEtran.TrExpr(p));
        }
      } else {
        typeAndAdditionalAntecedents = initEtran.TrBoundVariablesRename(boundVars, bvars, out substMap);
        if (!legacyConclusions) {
          typeAndAdditionalAntecedents = BplAnd(typeAndAdditionalAntecedents,
            ForallCallAllocation(boundVars, declaredBoundVars, bounds, substMap, initEtran));
        }
        if (additionalRange != null) {
          // additionalRange produces something of the form canCallAssumptions ==> TrExpr
          typeAndAdditionalAntecedents = BplAnd(typeAndAdditionalAntecedents, additionalRange(substMap, initEtran));
        }

        var p = Substitute(range, null, substMap);
        anteCanCalls = initEtran.CanCallAssumptionForVerification(p);
        ante = initEtran.TrExpr(p);

        var receiver = TranslatePostcondition(substMap, includeCanCalls);
        if (!legacyConclusions && definedness == null && s0.Method is TwoStateLemma) {
          // No check of the call precedes this fact, so it is limited to the calls that are allowed: the receiver
          // and the parameters that are not "new" are allocated in the previous state, and the others in the
          // current one (https://github.com/erniecohen/dafny/issues/815).
          if (!s0.Method.IsStatic) {
            AddCallAllocation(receiver, s0.Receiver.Type, true);
          }
          foreach (var formal in s0.Method.Ins) {
            AddCallAllocation(argsSubstMap[formal], argsSubstMap[formal].Type, formal.IsOld);
          }
        }

        tr = null;
        if (triggers != null) {
          foreach (var trigger in triggers) {
            Contract.Assert(trigger.Count != 0);
            var terms = trigger.ConvertAll(expr => {
              expr = Substitute(expr, receiver, argsSubstMap, s0.MethodSelect.TypeArgumentSubstitutionsWithParents());
              return callEtran.TrExpr(expr);
            });
            tr = new Trigger(trigger[0].Origin, true, terms, tr);
          }
        }
      }

      // TRIG (forall $ih#s0#0: Seq :: $Is($ih#s0#0, TSeq(TChar)) && $IsAlloc($ih#s0#0, TSeq(TChar), $initHeapForallStmt#0) && Seq#Length($ih#s0#0) != 0 && Seq#Rank($ih#s0#0) < Seq#Rank(s#0) ==> (forall i#2: int :: true ==> LitInt(0) <= i#2 && i#2 < Seq#Length($ih#s0#0) ==> char#ToInt(_module.CharChar.MinChar($LS($LZ), $Heap, this, $ih#s0#0)) <= char#ToInt($Unbox(Seq#Index($ih#s0#0, i#2)): char)))
      // TRIG (forall $ih#pat0#0: Seq, $ih#a0#0: Seq :: $Is($ih#pat0#0, TSeq(_module._default.Same0$T)) && $IsAlloc($ih#pat0#0, TSeq(_module._default.Same0$T), $initHeapForallStmt#0) && $Is($ih#a0#0, TSeq(_module._default.Same0$T)) && $IsAlloc($ih#a0#0, TSeq(_module._default.Same0$T), $initHeapForallStmt#0) && Seq#Length($ih#pat0#0) <= Seq#Length($ih#a0#0) && Seq#SameUntil($ih#pat0#0, $ih#a0#0, Seq#Length($ih#pat0#0)) && (Seq#Rank($ih#pat0#0) < Seq#Rank(pat#0) || (Seq#Rank($ih#pat0#0) == Seq#Rank(pat#0) && Seq#Rank($ih#a0#0) < Seq#Rank(a#0))) ==> _module.__default.IsRelaxedPrefixAux(_module._default.Same0$T, $LS($LZ), $Heap, $ih#pat0#0, $ih#a0#0, LitInt(1)))'
      // TRIG (forall $ih#m0#0: DatatypeType, $ih#n0#0: DatatypeType :: $Is($ih#m0#0, Tclass._module.Nat()) && $IsAlloc($ih#m0#0, Tclass._module.Nat(), $initHeapForallStmt#0) && $Is($ih#n0#0, Tclass._module.Nat()) && $IsAlloc($ih#n0#0, Tclass._module.Nat(), $initHeapForallStmt#0) && Lit(true) && (DtRank($ih#m0#0) < DtRank(m#0) || (DtRank($ih#m0#0) == DtRank(m#0) && DtRank($ih#n0#0) < DtRank(n#0))) ==> _module.__default.mult($LS($LZ), $Heap, $ih#m0#0, _module.__default.plus($LS($LZ), $Heap, $ih#n0#0, $ih#n0#0)) == _module.__default.mult($LS($LZ), $Heap, _module.__default.plus($LS($LZ), $Heap, $ih#m0#0, $ih#m0#0), $ih#n0#0))
      var body = BplImp(ante, post);
      if (includeCanCalls) {
        body = BplAnd(anteCanCalls, body);
      }
      body = BplImp(typeAndAdditionalAntecedents, body);
      var qq = new Bpl.ForallExpr(tok, bvars, tr, body);
      exporter.Add(TrAssumeCmd(tok, qq));

      // Conjoins to "post" the postcondition of the method for the actual arguments, and returns the actual receiver.
      BoogieWrapper TranslatePostcondition(Dictionary<IVariable, Expression> renaming, bool withCanCalls) {
        var typeSubstitution = s0.MethodSelect.TypeArgumentSubstitutionsWithParents();
        var receiver = new BoogieWrapper(initEtran.TrExpr(Substitute(s0.Receiver, null, renaming, typeSubstitution)), s0.Receiver.Type);
        for (int i = 0; i < s0.Method.Ins.Count; i++) {
          var arg = Substitute(s0.Args[i], null, renaming, typeSubstitution);  // substitute the renamed bound variables for the declared ones
          argsSubstMap.Add(s0.Method.Ins[i], new BoogieWrapper(initEtran.TrExpr(arg), s0.Args[i].Type));
        }
        foreach (var ens in ConjunctsOf(s0.Method.Ens)) {
          var p = Substitute(ens.E, receiver, argsSubstMap, typeSubstitution);  // substitute the call's actuals for the method's formals
          if (withCanCalls) {
            post = BplAnd(post, callEtran.CanCallAssumptionForVerification(p));
          }
          post = BplAnd(post, callEtran.TrExpr(p));
        }
        return receiver;
      }

      void AddCallAllocation(Expression actual, Type type, bool inPreviousState) {
        if (type.MayShowReferences) {
          var isAllocated = GetWhereClause(tok, initEtran.TrExpr(actual), type, inPreviousState ? callEtran.Old : initEtran, ISALLOC, true);
          if (isAllocated != null) {
            typeAndAdditionalAntecedents = BplAnd(typeAndAdditionalAntecedents, isAllocated);
          }
        }
      }
    }
  }

  /// <summary>
  /// The allocation, in the state of "etran", of the bound variables that the check of a call in a forall statement
  /// assumes to be allocated. "boundVars" are the variables of the exported fact and "renaming" gives their new names.
  /// </summary>
  private Bpl.Expr ForallCallAllocation(List<BoundVar> boundVars, List<BoundVar> declaredBoundVars, List<BoundedPool> bounds,
    Dictionary<IVariable, Expression> renaming, ExpressionTranslator etran) {
    var freeOfAlloc = BoundedPool.HasBounds(bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
    Bpl.Expr allocation = Bpl.Expr.True;
    foreach (var bv in boundVars) {
      var i = declaredBoundVars.IndexOf(bv);
      if (i >= 0 ? freeOfAlloc[i] : !bv.Type.MayShowReferences) {
        continue;
      }
      var isAllocated = GetWhereClause(bv.Origin, etran.TrExpr(renaming[bv]), bv.Type, etran, ISALLOC, true);
      if (isAllocated != null) {
        allocation = BplAnd(allocation, isAllocated);
      }
    }
    return allocation;
  }

  /// <summary>
  /// Whether the value of "e" depends on what "old" means.
  /// </summary>
  private static bool MentionsPreviousState(Expression e) {
    return e is OldExpr or UnchangedExpr or FreshExpr
      || e is FunctionCallExpr { Function: TwoStateFunction }
      || e is MemberSelectExpr { Member: TwoStateFunction or TwoStateLemma }
      || (e is StmtExpr s && s.S.SubExpressionsIncludingTransitiveSubStatements.Any(MentionsPreviousState))
      || e.SubExpressions.Any(MentionsPreviousState);
  }

  void TrForallAssign(ForallStmt s, SingleAssignStmt s0,
    BoogieStmtListBuilder definedness, BoogieStmtListBuilder updater, Variables locals, ExpressionTranslator etran) {
    // The statement:
    //   forall (x,y | Range(x,y)) {
    //     (a)   E(x,y) . f :=  G(x,y);
    //     (b)   A(x,y) [ I0(x,y), I1(x,y), ... ] :=  G(x,y);
    //   }
    // translate into:
    //   if (*) {
    //     // check definedness of Range
    //     var x,y;
    //     havoc x,y;
    //     CheckWellformed( Range );
    //     assume Range;
    //     // check definedness of the other expressions
    //     (a)
    //       CheckWellformed( E.F );
    //       check that E.f is in the modifies frame;
    //       CheckWellformed( G );
    //       check nat restrictions for the RHS
    //     (b)
    //       CheckWellformed( A[I0,I1,...] );
    //       check that A[I0,I1,...] is in the modifies frame;
    //       CheckWellformed( G );
    //       check nat restrictions for the RHS
    //     // check for duplicate LHSs
    //     var x', y';
    //     havoc x', y';
    //     assume Range[x,y := x',y'];
    //     assume !(x == x' && y == y');
    //     (a)
    //       assert E(x,y) != E(x',y') || G(x,y) == G(x',y');
    //     (b)
    //       assert !( A(x,y)==A(x',y') && I0(x,y)==I0(x',y') && I1(x,y)==I1(x',y') && ... ) || G(x,y) == G(x',y');
    //
    //     assume false;
    //
    //   } else {
    //     var oldHeap := $Heap;
    //     havoc $Heap;
    //     assume $HeapSucc(oldHeap, $Heap);
    //     (a)
    //       assume (forall o: ref, F: Field ::
    //         { $Heap[o,F] }
    //         $Heap[o,F] = oldHeap[o,F] ||
    //         (exists x,y :: Range(x,y) && o == E(x,y) && F = f));
    //       assume (forall x,y ::  Range ==> $Heap[ E[$Heap:=oldHeap], F] == G[$Heap:=oldHeap]); (**)
    //     (b)
    //       assume (forall o: ref, F: Field ::
    //         { $Heap[o,F] }
    //         $Heap[o,F] = oldHeap[o,F] ||
    //         (exists x,y :: Range(x,y) && o == A(x,y) && F = Index(I0,I1,...)));
    //       assume (forall x,y ::  Range ==> $Heap[ A[$Heap:=oldHeap], Index(I0,I1,...)] == G[$Heap:=oldHeap]); (**)
    //   }
    //
    // Note: In order to get a good trigger for the quantifiers (**), we will attempt to make the parameters
    // that select from $Heap in the LHS of the equalities as plain as possible.  This involves taking the inverse
    // of an expression, which isn't always easy or possible, so we settle for handling some common cases.  In
    // particular, we change:
    //   0: forall i | R(i) { F(i).f := E(i); }
    //   1: forall i | R(i) { A[F(i)] := E(i); }
    //   2: forall i | R(i) { F(i)[N] := E(i); }
    // where f is some field and A and N are expressions that do not depend on i, into:
    //   0: forall j | Q(j) { j.f := E(F-1(j)); }
    //   1: forall j | Q(j) { A[j] := E(F-1(j)); }
    //   2: forall j | Q(j) { j[N] := E(F-1(j)); }
    // where we ensure that, for all i and j:
    //   R(i) && j == F(i)    <==>    Q(j) && F-1(j) == i
    // If the transformation succeeds, we use, respectively, j.f, A[j], and j[N] (each evaluated in the new heap) as
    // the trigger of the quantifier generated.

    var substMap = SetupBoundVarsAsLocals(s.BoundVars, definedness, locals, etran);
    Expression range = Substitute(s.Range, null, substMap);
    TrStmt_CheckWellformed(range, definedness, locals, etran, false);
    definedness.Add(TrAssumeCmd(s.Range.Origin, etran.TrExpr(range)));

    var lhs = Substitute(s0.Lhs.Resolved, null, substMap);
    // Before "new;", a field of "this" is in its stand-in, not in the heap.  Like a single assignment (see
    // ProcessLhss), an assignment to it needs neither a check of the left-hand side nor a modifies clause.
    var assignsSurrogate = inBodyInitContext && lhs is MemberSelectExpr { Member: Field } fieldLhs &&
      Expression.AsThis(fieldLhs.Obj) != null;
    if (!assignsSurrogate) {
      TrStmt_CheckWellformed(lhs, definedness, locals, etran, false);
    }
    string description = GetObjFieldDetails(lhs, etran, out var obj, out var F);
    var (lhsObj, lhsField) = lhs switch {
      MemberSelectExpr e => (e.Obj, e.Member as Field),
      SeqSelectExpr e => (e.Seq, null),
      MultiSelectExpr e => (e.Array, null),
      _ => throw new Cce.UnreachableException()
    };
    if (!assignsSurrogate) {
      var desc = new Modifiable(description, GetContextModifiesFrames(), lhsObj, lhsField);
      definedness.Add(Assert(lhs.Origin, Bpl.Expr.SelectTok(lhs.Origin, etran.ModifiesFrame(lhs.Origin), obj, F),
        desc, definedness.Context));
      CheckIteratorWrite(lhs.Origin, lhsObj, obj, definedness, etran);
    }
    if (s0.Rhs is HavocRhs && lhsField != null && ChecksIteratorNewSet(out _)) {
      // the assigned value is arbitrary, like that of a fresh variable
      var arbitrary = locals.GetOrAdd(new Bpl.LocalVariable(s0.Origin,
        new Bpl.TypedIdent(s0.Origin, CurrentIdGenerator.FreshId("$rhs#"), TrType(lhsField.Type))));
      Check_NewRestrictions(lhs.Origin, lhsObj, obj, lhsField, new Bpl.IdentifierExpr(s0.Origin, arbitrary), definedness, etran);
    }
    if (s0.Rhs is ExprRhs) {
      var r = (ExprRhs)s0.Rhs;
      var rhs = Substitute(r.Expr, null, substMap);
      TrStmt_CheckWellformed(rhs, definedness, locals, etran, false);
      // check nat restrictions for the RHS
      Type lhsType;
      if (lhs is MemberSelectExpr) {
        lhsType = ((MemberSelectExpr)lhs).Type;
      } else if (lhs is SeqSelectExpr) {
        lhsType = ((SeqSelectExpr)lhs).Type;
      } else {
        lhsType = ((MultiSelectExpr)lhs).Type;
      }
      var translatedRhs = etran.TrExpr(rhs);
      CheckSubrange(r.Origin, translatedRhs, rhs.Type, lhsType, rhs, definedness, etran: etran);
      if (lhs is MemberSelectExpr) {
        var fse = (MemberSelectExpr)lhs;
        Contract.Assert(lhsField != null);
        Check_NewRestrictions(fse.Origin, fse.Obj, obj, lhsField, translatedRhs, definedness, etran);
      }
    }

    // check for duplicate LHSs
    if (s0.Rhs is ExprRhs) {  // if Rhs denotes a havoc, then no duplicate check is performed
      var substMapPrime = SetupBoundVarsAsLocals(s.BoundVars, definedness, locals, etran);
      var lhsPrime = Substitute(s0.Lhs.Resolved, null, substMapPrime);
      range = Substitute(s.Range, null, substMapPrime);
      definedness.Add(TrAssumeCmd(range.Origin, etran.TrExpr(range)));
      // assume !(x == x' && y == y');
      Bpl.Expr eqs = Bpl.Expr.True;
      foreach (var bv in s.BoundVars) {
        var x = substMap[bv];
        var xPrime = substMapPrime[bv];
        // TODO: in the following line, is the term equality okay, or does it have to include things like Set#Equal sometimes too?
        eqs = BplAnd(eqs, Bpl.Expr.Eq(etran.TrExpr(x), etran.TrExpr(xPrime)));
      }
      definedness.Add(TrAssumeCmd(s.Origin, Bpl.Expr.Not(eqs)));
      GetObjFieldDetails(lhsPrime, etran, out var objPrime, out var FPrime);
      var Rhs = ((ExprRhs)s0.Rhs).Expr;
      var rhs = etran.TrExpr(Substitute(Rhs, null, substMap));
      var rhsPrime = etran.TrExpr(Substitute(Rhs, null, substMapPrime));
      var lhsComponents = new List<Expression> { lhsObj };
      if (lhs is SeqSelectExpr sse) {
        lhsComponents.Add(sse.E0);
      } else if (lhs is MultiSelectExpr multi) {
        lhsComponents.AddRange(multi.Indices);
      }

      definedness.Add(Assert(s0.Origin,
        BplOr(
          BplOr(Bpl.Expr.Neq(obj, objPrime), Bpl.Expr.Neq(F, FPrime)),
          Bpl.Expr.Eq(rhs, rhsPrime)),
        new ForallLHSUnique(s.BoundVars, s.Range, lhsComponents, Rhs), definedness.Context));
    }

    definedness.Add(TrAssumeCmd(s.Origin, Bpl.Expr.False));

    // Now for the translation of the update itself

    if (assignsSurrogate) {
      TrForallAssignSurrogate(s, s0, (MemberSelectExpr)s0.Lhs.Resolved, updater, locals, etran);
      return;
    }

    Bpl.IdentifierExpr prevHeap = GetPrevHeapVar_IdExpr(s.Origin, locals);
    var prevEtran = options.Get(CommonOptionBag.LegacyOldInNewHeap)
      ? new ExpressionTranslator(this, Predef, prevHeap, etran.scope)
      : new ExpressionTranslator(this, Predef, prevHeap, etran.Old.HeapExpr, etran.scope);
    updater.Add(Bpl.Cmd.SimpleAssign(s.Origin, prevHeap, etran.HeapExpr));
    updater.Add(new Bpl.HavocCmd(s.Origin, [etran.HeapCastToIdentifierExpr]));
    updater.Add(TrAssumeCmd(s.Origin, HeapSucc(prevHeap, etran.HeapExpr)));

    // Here comes:
    //   assume (forall o: ref, f: Field ::
    //     { $Heap[o,f] }
    //     $Heap[o,f] = oldHeap[o,f] ||
    //     (exists x,y :: Range(x,y)[$Heap:=oldHeap] &&
    //                    o == Object(x,y)[$Heap:=oldHeap] && f == Field(x,y)[$Heap:=oldHeap]));
    Bpl.BoundVariable oVar = new Bpl.BoundVariable(s.Origin, new Bpl.TypedIdent(s.Origin, "$o", Predef.RefType));
    Bpl.IdentifierExpr o = new Bpl.IdentifierExpr(s.Origin, oVar);
    Bpl.BoundVariable fVar = new Bpl.BoundVariable(s.Origin, new Bpl.TypedIdent(s.Origin, "$f", Predef.FieldName(s.Origin)));
    Bpl.IdentifierExpr f = new Bpl.IdentifierExpr(s.Origin, fVar);
    Bpl.Expr heapOF = ReadHeap(s.Origin, etran.HeapExpr, o, f);
    Bpl.Expr oldHeapOF = ReadHeap(s.Origin, prevHeap, o, f);
    List<bool> freeOfAlloc = BoundedPool.HasBounds(s.Bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
    List<Variable> xBvars = [];
    var xBody = etran.TrBoundVariables(s.BoundVars, xBvars, null, freeOfAlloc);
    xBody = BplAnd(xBody, prevEtran.TrExpr(s.Range));
    GetObjFieldDetails(s0.Lhs.Resolved, prevEtran, out var xObj, out var xField);
    xBody = BplAnd(xBody, Bpl.Expr.Eq(o, xObj));
    xBody = BplAnd(xBody, Bpl.Expr.Eq(f, xField));
    //TRIG (exists k#2: int :: (k#2 == LitInt(0 - 3) || k#2 == LitInt(4)) && $o == read($prevHeap, this, _module.MyClass.arr) && $f == MultiIndexField(IndexField(i#0), j#0))
    Bpl.Expr xObjField = new Bpl.ExistsExpr(s.Origin, xBvars, xBody);  // LL_TRIGGER
    Bpl.Expr body = BplOr(Bpl.Expr.Eq(heapOF, oldHeapOF), xObjField);
    var tr = new Trigger(s.Origin, true, new List<Expr>() { heapOF });
    Bpl.Expr qq = new Bpl.ForallExpr(s.Origin, [], [oVar, fVar], null, tr, body);
    updater.Add(TrAssumeCmd(s.Origin, qq));

    if (s.EffectiveEnsuresClauses != null) {
      foreach (ForallExpr expr in s.EffectiveEnsuresClauses) {
        BinaryExpr term = (BinaryExpr)expr.Term;
        Contract.Assert(term != null);
        var e0 = ((BinaryExpr)term).E0.Resolved;
        var e1 = ((BinaryExpr)term).E1;
        qq = TrForall_NewValueAssumption(expr.Origin, expr.BoundVars, expr.Bounds, expr.Range, e0, e1, expr.Attributes, etran, prevEtran);
        updater.Add(TrAssumeCmd(s.Origin, qq));
      }
    }
  }

  /// <summary>
  /// Translate the update of a forall statement that assigns a field of "this" before "new;":
  ///   if (*) {
  ///     havoc x,y;
  ///     assume Range(x,y);
  ///     defass#this.f := true;
  ///     this.f := G(x,y);
  ///   } else {
  ///     assume (forall x,y :: !Range(x,y));
  ///   }
  /// where this.f is the stand-in of the field. All values of x,y in the range give the same G(x,y), because that has
  /// been checked.
  /// </summary>
  private void TrForallAssignSurrogate(ForallStmt s, SingleAssignStmt s0, MemberSelectExpr lhs,
    BoogieStmtListBuilder updater, Variables locals, ExpressionTranslator etran) {
    var tok = s.Origin;
    var field = (Field)lhs.Member;
    var name = SurrogateName(field);
    var surrogate = new Bpl.IdentifierExpr(lhs.Origin, name, TrType(field.Type));

    var assigned = new BoogieStmtListBuilder(this, options, updater.Context);
    var substMap = SetupBoundVarsAsLocals(s.BoundVars, assigned, locals, etran);
    var range = Substitute(s.Range, null, substMap);
    assigned.Add(TrAssumeCmd(tok, etran.CanCallAssumptionForVerification(range)));
    assigned.Add(TrAssumeCmd(tok, etran.TrExpr(range)));
    if (s0.Rhs is ExprRhs exprRhs) {
      var rhs = Substitute(exprRhs.Expr, null, substMap);
      assigned.Add(TrAssumeCmd(tok, etran.CanCallAssumptionForVerification(rhs)));
      var value = AdaptBoxing(rhs.Origin, etran.TrExpr(rhs), rhs.Type, lhs.Type);
      assigned.Add(Bpl.Cmd.SimpleAssign(tok, surrogate, CondApplyBox(rhs.Origin, value, lhs.Type, field.Type)));
    } else {
      assigned.Add(new Bpl.HavocCmd(tok, [surrogate]));
      // As for a single assignment, an arbitrary value has the type of the field if that type has any values.
      if (lhs.Type.IsNonempty &&
          GetWhereClause(tok, CondApplyUnbox(tok, surrogate, field.Type, lhs.Type), lhs.Type, etran, NOALLOC) is { } hasType) {
        assigned.Add(TrAssumeCmd(tok, hasType));
      }
    }
    if (DefiniteAssignmentTrackers.TryGetValue(name, out var tracker) &&
        (s0.Rhs is not HavocRhs || field.Type.HavocCountsAsDefiniteAssignment(field.IsGhost))) {
      assigned.Add(Bpl.Cmd.SimpleAssign(tok, tracker, Bpl.Expr.True));
    }

    var unchanged = new BoogieStmtListBuilder(this, options, updater.Context);
    List<Variable> bvars = [];
    var typeAntecedent = etran.TrBoundVariables(s.BoundVars, bvars);
    var emptyRange = BplAnd(etran.CanCallAssumptionForVerification(s.Range), Bpl.Expr.Not(etran.TrExpr(s.Range)));
    unchanged.Add(TrAssumeCmd(tok,
      new Bpl.ForallExpr(tok, bvars, TrTrigger(etran, s.Attributes, tok), BplImp(typeAntecedent, emptyRange))));

    updater.Add(new Bpl.IfCmd(tok, null, assigned.Collect(tok), null, unchanged.Collect(tok)));
  }

  /// <summary>
  /// Generate:
  ///   assume (forall x,y :: Types(x,y) ==>
  ///                         Range#canCall AND
  ///                         (Range(x,y)[$Heap:=oldHeap] ==>
  ///                           $Heap[ Object(x,y)[$Heap:=oldHeap], Field(x,y)[$Heap:=oldHeap] ] == G[$Heap:=oldHeap])));
  /// where
  ///   Types(x,y)    is the type antecedent of the bound variables, outermost because Range#canCall
  ///                 holds only for values of those types
  ///   x,y           represent boundVars
  ///   Object(x,y)   is the first part of lhs
  ///   Field(x,y)    is the second part of lhs
  ///   G             is rhs
  /// If lhsAsTrigger is true, then use the LHS of the equality above as the trigger; otherwise, don't specify any trigger.
  /// </summary>
  private Bpl.Expr TrForall_NewValueAssumption(IOrigin tok, List<BoundVar> boundVars, List<BoundedPool> bounds, Expression range, Expression lhs, Expression rhs, Attributes attributes, ExpressionTranslator etran, ExpressionTranslator prevEtran) {
    Contract.Requires(tok != null);
    Contract.Requires(boundVars != null);
    Contract.Requires(bounds != null);
    Contract.Requires(range != null);
    Contract.Requires(lhs != null);
    Contract.Requires(rhs != null);
    Contract.Requires(etran != null);
    Contract.Requires(prevEtran != null);

    List<bool> freeOfAlloc = BoundedPool.HasBounds(bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
    var xBvars = new List<Variable>();
    Bpl.Expr typeAntecedent = etran.TrBoundVariables(boundVars, xBvars, null, freeOfAlloc);
    Bpl.Expr xAnte = prevEtran.TrExpr(range);
    var g = prevEtran.TrExpr(rhs);
    GetObjFieldDetails(lhs, prevEtran, out var obj, out var field);
    var xHeapOF = ReadHeap(tok, etran.HeapExpr, obj, field);

    // The heap stores a value whose Boogie type is Box, an ORDINAL among them, as
    // it is (see "UpdateHeap" and the field reads in the expression translator).
    // "ApplyBox" alone looks only at the Boogie expression, and boxed an ORDINAL
    // right-hand side such as "o + 1" (https://github.com/erniecohen/dafny/issues/363).
    if (CarriesNewtypeTag(rhs.Type)) {
      g = BoxIfNecessary(rhs.Origin, g, rhs.Type);
    } else if (!ModeledAsBoxType(rhs.Type) && !IsBoxTypedWithoutBeingBoxed(rhs.Type)) {
      g = ApplyBox(rhs.Origin, g);
    }

    Bpl.Trigger tr = null;
    var argsEtran = etran.WithNoLits();
    foreach (var aa in attributes.AsEnumerable()) {
      if (aa.Name == "trigger" && aa.Args.Count != 0) {
        List<Bpl.Expr> tt = [];
        foreach (var arg in aa.Args) {
          if (arg == lhs) {
            tt.Add(xHeapOF);
          } else {
            tt.Add(argsEtran.TrExpr(arg));
          }
        }
        tr = new Bpl.Trigger(tok, true, tt, tr);
      }
    }
    var canCalls = BplAnd(prevEtran.CanCallAssumptionForVerification(lhs), prevEtran.CanCallAssumptionForVerification(rhs));
    var canCallRange = prevEtran.CanCallAssumptionForVerification(range);
    var body = BplAnd(canCalls, Bpl.Expr.Eq(xHeapOF, g));
    body = BplImp(xAnte, body);
    body = BplAnd(canCallRange, body);
    body = BplImp(typeAntecedent, body);
    return new Bpl.ForallExpr(tok, xBvars, tr, body);
  }

  IEnumerable<Statement> TransitiveSubstatements(Statement s) {
    yield return s;
    foreach (var ss in s.SubStatements.SelectMany(TransitiveSubstatements)) {
      yield return ss;
    }
  }

  void TrForallProof(ForallStmt forallStmt, BoogieStmtListBuilder definedness, BoogieStmtListBuilder exporter,
    Variables locals, ExpressionTranslator etran) {
    // Translate:
    //   forall (x,y | Range(x,y))
    //     ensures Post(x,y);
    //   {
    //     Body;
    //   }
    // as:
    //   if (*) {
    //     var x,y;
    //     havoc x,y;
    //     CheckWellformed( Range );
    //     assume Range(x,y);
    //     CheckWellformed( Post );
    //     Tr( Body );       // include only if there is a Body
    //     assert Post;      // include only if there is a Body
    //     assume false;
    //   } else {
    //     assume (forall x,y :: Range(x,y) ==> Post(x,y));
    //   }

    if (forallStmt.BoundVars.Count != 0) {
      // Note, it would be nicer (and arguably more appropriate) to do a SetupBoundVarsAsLocals
      // here (rather than a TrBoundVariables).  However, there is currently no way to apply
      // a substMap to a statement (in particular, to s.Body), so that doesn't work here.
      List<bool> freeOfAlloc = BoundedPool.HasBounds(forallStmt.Bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);

      var bVars = new List<Variable>();
      var typeAntecedent = etran.TrBoundVariables(forallStmt.BoundVars, bVars, locals, freeOfAlloc);
      var havocIds = new List<Bpl.IdentifierExpr>();
      foreach (Bpl.Variable bv in bVars) {
        havocIds.Add(new Bpl.IdentifierExpr(forallStmt.Origin, bv));
      }
      definedness.Add(new Bpl.HavocCmd(forallStmt.Origin, havocIds));
      definedness.Add(TrAssumeCmd(forallStmt.Origin, typeAntecedent));
    }
    TrStmt_CheckWellformed(forallStmt.Range, definedness, locals, etran, false);
    definedness.Add(TrAssumeCmdWithDependencies(etran, forallStmt.Range.Origin, forallStmt.Range, "forall statement range"));

    var ensuresDefinedness = new BoogieStmtListBuilder(this, options, definedness.Context);
    foreach (var ens in ConjunctsOf(forallStmt.Ens)) {
      TrStmt_CheckWellformed(ens.E, ensuresDefinedness, locals, etran, false);
      ensuresDefinedness.Add(TrAssumeCmdWithDependencies(etran, ens.E.Origin, ens.E, "forall statement ensures clause"));
    }
    PathAsideBlock(forallStmt.Origin, ensuresDefinedness, definedness);

    if (forallStmt.Body != null) {
      // Preserve the legacy proof-body scope, including definitions revealed
      // for the existing forall postcondition checks that follow the body.
      TrStmt(forallStmt.Body, definedness, locals, etran);

      // check that postconditions hold
      foreach (var ens in ConjunctsOf(forallStmt.Ens)) {
        definedness.Add(TrAssumeCmd(ens.E.Origin, etran.CanCallAssumptionForVerification(ens.E)));

        var pieces = options.Get(CommonOptionBag.ConsistentObligationChecks)
          ? LowerProposition(definedness.Context, ens.E, etran).Pieces.ToList()
          : TrSplitExpr(definedness.Context, ens.E, etran, true, out _);
        foreach (var split in pieces) {
          if (split.IsChecked) {
            definedness.Add(Assert(split.Tok, split.E, new ForallPostcondition(ens.E), definedness.Context));
          }
        }
      }
    }

    definedness.Add(TrAssumeCmd(forallStmt.Origin, Bpl.Expr.False));

    // Now for the other branch, where the ensures clauses are exported.
    // If the forall body has side effect such as call to a reveal function,
    // it needs to be exported too.
    var se = forallStmt.Body == null ? Bpl.Expr.True : TrFunctionSideEffect(forallStmt.Body, etran);
    var substMap = new Dictionary<IVariable, Expression>();
    var p = Substitute(forallStmt.EffectiveEnsuresClauses[0], null, substMap);
    exporter.Add(TrAssumeCmd(forallStmt.Origin, etran.CanCallAssumptionForVerification(p)));
    var qq = etran.TrExpr(p);
    if (forallStmt.BoundVars.Count != 0) {
      exporter.Add(TrAssumeCmd(forallStmt.Origin, BplAnd(se, qq)));
    } else {
      exporter.Add(TrAssumeCmd(forallStmt.Origin, BplAnd(se, ((Bpl.ForallExpr)qq).Body)));
    }
  }
}
