using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Numerics;
using Dafny;
using Microsoft.BaseTypes;
using Microsoft.Boogie;
using Bpl = Microsoft.Boogie;
using static Microsoft.Dafny.Util;

namespace Microsoft.Dafny {
  public partial class BoogieGenerator {
    public partial class ExpressionTranslator {
      private DafnyOptions options;

      // HeapExpr == null ==> translation of pure (no-heap) expression
      readonly Boogie.Expr _the_heap_expr;
      public Boogie.Expr HeapExpr {
        // The increment of Statistics_HeapUses in the following line is a hack and not entirely a good idea.
        // Not only does one need to be careful not to mention HeapExpr in contracts (in particular, in ObjectInvariant()
        // below), but also, the debugger may invoke HeapExpr and that will cause an increment as well.
        get { Statistics_HeapUses++; return _the_heap_expr; }
      }

      public Boogie.Expr HeapExprForArrow(Type arrowType) {
        if (arrowType.IsArrowTypeWithoutReadEffects) {
          return BoogieGenerator.NewOneHeapExpr(arrowType.Origin);
        } else {
          return HeapExpr;
        }
      }

      /// <summary>
      /// Return HeapExpr as an IdentifierExpr.
      /// CAUTION: This getter should be used only if the caller "knows" that HeapExpr really is an IdentifierExpr.
      /// </summary>
      public Boogie.IdentifierExpr HeapCastToIdentifierExpr {
        get {
          Contract.Assume(HeapExpr is Boogie.IdentifierExpr);
          return (Boogie.IdentifierExpr)HeapExpr;
        }
      }

      public readonly PredefinedDecls Predef;
      public readonly BoogieGenerator BoogieGenerator;
      public readonly string This;
      public readonly string readsFrame; // the name of the context's frame variable for reading state.
                                         // May be null to indicate the context's reads frame is * and doesn't require any reads checks.
      public readonly IFrameScope scope; // lambda, function or predicate
      public readonly string modifiesFrame; // the name of the context's frame variable for writing state.
      readonly Function applyLimited_CurrentFunction;
      internal readonly FuelSetting layerInterCluster;
      internal readonly FuelSetting layerIntraCluster = null;  // a value of null says to do the same as for inter-cluster calls
      public int Statistics_CustomLayerFunctionCount = 0;
      public int Statistics_HeapAsQuantifierCount = 0;
      public int Statistics_HeapUses = 0;
      public readonly bool stripLits = false;
      [ContractInvariantMethod]
      void ObjectInvariant() {
        // In the following line, it is important to use _the_heap_expr directly, rather than HeapExpr, because
        // the HeapExpr getter has a side effect on Statistics_HeapUses.
        Contract.Invariant(_the_heap_expr == null || _the_heap_expr is Boogie.OldExpr || _the_heap_expr is Boogie.IdentifierExpr);
        Contract.Invariant(Predef != null);
        Contract.Invariant(BoogieGenerator != null);
        Contract.Invariant(This != null);
        Contract.Invariant(modifiesFrame != null);
        Contract.Invariant(layerInterCluster != null);
        Contract.Invariant(0 <= Statistics_CustomLayerFunctionCount);
      }

      /// <summary>
      /// This is the most general constructor.  It is private and takes all the parameters.  Whenever
      /// one ExpressionTranslator is constructed from another, unchanged parameters are just copied in.
      /// </summary>
      ExpressionTranslator(BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.Expr heap, string thisVar,
        Function applyLimitedCurrentFunction, FuelSetting layerInterCluster, FuelSetting layerIntraCluster, IFrameScope scope,
        string readsFrame, string modifiesFrame, bool stripLits, CanCallOptions selfCallAllowance) {

        Contract.Requires(boogieGenerator != null);
        Contract.Requires(predef != null);
        Contract.Requires(thisVar != null);
        Contract.Requires(readsFrame != null);
        Contract.Requires(modifiesFrame != null);

        this.BoogieGenerator = boogieGenerator;
        this.Predef = predef;
        this._the_heap_expr = heap;
        this.This = thisVar;
        this.applyLimited_CurrentFunction = applyLimitedCurrentFunction;
        this.layerInterCluster = layerInterCluster;
        if (layerIntraCluster == null) {
          this.layerIntraCluster = layerInterCluster;
        } else {
          this.layerIntraCluster = layerIntraCluster;
        }

        this.scope = scope;
        this.readsFrame = readsFrame;
        this.modifiesFrame = modifiesFrame;
        this.stripLits = stripLits;
        this.selfCallAllowance = selfCallAllowance;
        this.options = boogieGenerator.options;
      }

      public static Boogie.IdentifierExpr HeapIdentifierExpr(PredefinedDecls predef, Boogie.IToken heapToken) {
        return new Boogie.IdentifierExpr(heapToken, predef.HeapVarName, predef.HeapType);
      }

      public ExpressionTranslator(BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.IToken heapToken, IFrameScope scope)
        : this(boogieGenerator, predef, HeapIdentifierExpr(predef, heapToken), scope) {
        Contract.Requires(boogieGenerator != null);
        Contract.Requires(predef != null);
        Contract.Requires(heapToken != null);
      }

      public ExpressionTranslator(BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.Expr heap, IFrameScope scope)
        : this(boogieGenerator, predef, heap, scope, "this") {
        Contract.Requires(boogieGenerator != null);
        Contract.Requires(predef != null);
      }

      public ExpressionTranslator(BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.Expr heap, Boogie.Expr oldHeap, IFrameScope scope)
        : this(boogieGenerator, predef, heap, scope, "this") {
        Contract.Requires(boogieGenerator != null);
        Contract.Requires(predef != null);
        Contract.Requires(oldHeap != null);

        var old = new ExpressionTranslator(boogieGenerator, predef, oldHeap, scope);
        old.oldEtran = old;
        this.oldEtran = old;
      }

      public ExpressionTranslator(BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.Expr heap, IFrameScope scope, string thisVar)
        : this(boogieGenerator, predef, heap, thisVar, null, new FuelSetting(boogieGenerator, 1), null, scope, "$_ReadsFrame", "$_ModifiesFrame", false, null) {
        Contract.Requires(boogieGenerator != null);
        Contract.Requires(predef != null);
        Contract.Requires(thisVar != null);
      }

      public ExpressionTranslator(ExpressionTranslator etran, Boogie.Expr heap)
        : this(etran.BoogieGenerator, etran.Predef, heap, etran.This, etran.applyLimited_CurrentFunction, etran.layerInterCluster, etran.layerIntraCluster, etran.scope, etran.readsFrame, etran.modifiesFrame, etran.stripLits, etran.selfCallAllowance) {
        Contract.Requires(etran != null);
      }

      public ExpressionTranslator WithReadsFrame(string newReadsFrame, IFrameScope frameScope) {
        return WithFrames(newReadsFrame, modifiesFrame, frameScope);
      }
      public ExpressionTranslator WithReadsFrame(string newReadsFrame) {
        return WithFrames(newReadsFrame, modifiesFrame, scope);
      }

      public ExpressionTranslator WithModifiesFrame(string newModifiesFrame) {
        return WithFrames(readsFrame, newModifiesFrame, scope);
      }

      private ExpressionTranslator WithFrames(string newReadsFrame, string newModifiesFrame, IFrameScope newScope) {
        ExpressionTranslator InHeap(Boogie.Expr heap) => new(BoogieGenerator, Predef, heap, This, applyLimited_CurrentFunction,
          layerInterCluster, layerIntraCluster, newScope, newReadsFrame, newModifiesFrame, stripLits, selfCallAllowance);

        var et = InHeap(HeapExpr);
        if (oldEtran != null && KeepsOldState) {
          var old = InHeap(oldEtran.HeapExpr);
          old.oldEtran = old;
          et.oldEtran = old;
        }
        return et;
      }

      // The options CanCallAssumption uses when its caller passes none. While translating a function's own
      // specification, this is the function's self-call allowance, so that no CanCall assumed there triggers the
      // consequence axiom and thereby the postconditions being checked.
      private CanCallOptions selfCallAllowance;

      /// <summary>
      /// Returns a translator for the specification of "f", which never assumes the CanCall of "f" at its own
      /// arguments (https://github.com/erniecohen/dafny/issues/810). The hidden --legacy-postcondition-self-calls
      /// omits this allowance.
      /// </summary>
      public ExpressionTranslator WithSelfCallAllowance(Function f, bool alsoForOverride = false) {
        if (options.Get(CommonOptionBag.LegacyPostconditionSelfCalls)) {
          return this;
        }
        var et = CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, readsFrame, modifiesFrame, stripLits);
        et.SetSelfCallAllowance(new CanCallOptions(false, f, alsoForOverride));
        return et;
      }

      private void SetSelfCallAllowance(CanCallOptions allowance) {
        selfCallAllowance = allowance;
        if (oldEtran != null) {
          oldEtran.selfCallAllowance = allowance;
        }
      }

      internal IOrigin GetToken(Expression expression) {
        return BoogieGenerator.GetToken(expression);
      }

      ExpressionTranslator oldEtran;
      public ExpressionTranslator Old {
        get {
          Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

          if (oldEtran == null) {
            oldEtran = new ExpressionTranslator(BoogieGenerator, Predef, new Boogie.OldExpr(HeapExpr.tok, HeapExpr), This, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, scope, readsFrame, modifiesFrame, stripLits, selfCallAllowance);
            oldEtran.oldEtran = oldEtran;
          }
          return oldEtran;
        }
      }

      public ExpressionTranslator OldAt(Label/*?*/ label) {
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);
        if (label == null) {
          return Old;
        }

        return WithHeapVariable("$Heap_at_" + label.AssignUniqueId(BoogieGenerator.CurrentIdGenerator));
      }

      /// <summary>
      /// Returns a translator like this one, in which "old" denotes the state that "old" translates in.
      /// </summary>
      public ExpressionTranslator WithOld(ExpressionTranslator old) {
        Contract.Requires(old != null);
        var et = new ExpressionTranslator(this, HeapExpr);
        et.oldEtran = old;
        return et;
      }

      private bool KeepsOldState => !options.Get(CommonOptionBag.LegacyOldInNewHeap);

      /// <summary>
      /// Returns a translator like this one for the state "heap", in which "old" still denotes the state that it
      /// denotes here. Without the latter, it would denote old(heap), which is "heap" itself if that is a local or
      /// bound variable (https://github.com/erniecohen/dafny/issues/877).
      /// </summary>
      public ExpressionTranslator InHeap(Boogie.Expr heap) {
        Contract.Requires(heap != null);
        var et = new ExpressionTranslator(this, heap);
        return KeepsOldState && _the_heap_expr != null ? et.WithOld(Old) : et;
      }

      public ExpressionTranslator WithHeapVariable(string heapVariableName) {
        var heapAt = new Boogie.IdentifierExpr(Token.NoToken, heapVariableName, Predef.HeapType);
        return new ExpressionTranslator(BoogieGenerator, Predef, heapAt, This, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, scope, readsFrame, modifiesFrame, stripLits, selfCallAllowance);
      }

      /// <summary>
      /// Returns the translator for a labeled precondition of a two-state lemma or function, given the one for its body.
      /// "reveal" assumes the precondition wherever it occurs, also in an "old" expression, where $Heap is set to the
      /// previous state for the time of the statement. So the current state has to be given by the parameter that holds it.
      /// </summary>
      public ExpressionTranslator ForLabeledTwoStatePrecondition() =>
        options.Get(CommonOptionBag.LegacyHeapAssumptions) ? this : WithHeapVariable("current$Heap").WithOld(Old);

      public bool UsesOldHeap {
        get {
          return HeapExpr is Boogie.OldExpr || (HeapExpr is Boogie.IdentifierExpr ide && ide.Name.StartsWith("$Heap_at_"));
        }
      }

      /// <summary>
      /// Whether this translator translates "old" expressions: its heap is a previous state, whose allocated
      /// objects may be fewer than the ones that exist.
      /// </summary>
      private bool InPreviousState =>
        UsesOldHeap ||
        HeapExpr is Boogie.IdentifierExpr { Name: "previous$Heap" or "$_OldIterHeap" or "$heap$old" } ||
        // As a local variable, $prevHeap is the heap before the updates of one statement, which allocate nothing
        HeapExpr is Boogie.IdentifierExpr { Name: "$prevHeap", Decl: not Boogie.LocalVariable };

      /// <summary>
      /// For each bound variable, whether its domain needs no allocation antecedent.  In the state in which an
      /// expression is evaluated, a bound such as "x in s" implies that x is allocated.  In a previous state it
      /// does not, since s may hold objects that were allocated later.  The well-formedness check assumes there
      /// that x is allocated, so the domain has to say so (https://github.com/erniecohen/dafny/issues/816).
      /// Null if there are no bounds and nothing needs an antecedent.
      /// </summary>
      public List<bool> FreeOfAlloc(List<BoundVar> boundVars, List<BoundedPool> bounds) {
        var freeOfAlloc = BoundedPool.HasBounds(bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
        if (!RestrictsOldDomains || !boundVars.Any(bv => bv.Type.MayShowReferences)) {
          return freeOfAlloc;
        }
        return boundVars.Select((bv, i) => (freeOfAlloc == null || freeOfAlloc[i]) && !bv.Type.MayShowReferences).ToList();
      }

      /// <summary>
      /// Whether bound variables and witnesses have to be allocated in the state of this translator, whatever their bounds.
      /// </summary>
      public bool RestrictsOldDomains => InPreviousState && !options.Get(CommonOptionBag.LegacyOldStateDomains);

      /// <summary>
      /// What a statement inside an "old" expression may assume of the values of its local variables. They are values
      /// of the enclosing code, which need not be allocated in the previous state that this translator translates in.
      /// </summary>
      public IsAllocType AllocationOfLocals(IsAllocType inCurrentState) =>
        InPreviousState && !options.Get(CommonOptionBag.LegacyHeapAssumptions) ? NOALLOC : inCurrentState;

      public ExpressionTranslator WithLayer(Boogie.Expr layerArgument) {
        // different layer and 0 fuel amount.
        Contract.Requires(layerArgument != null);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, null, new FuelSetting(BoogieGenerator, 0, layerArgument), new FuelSetting(BoogieGenerator, 0, layerArgument), readsFrame, modifiesFrame, stripLits);
      }

      internal ExpressionTranslator WithCustomFuelSetting(CustomFuelSettings customSettings) {
        // Use the existing layers but with some per-function customizations
        Contract.Requires(customSettings != null);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, null, layerInterCluster.WithContext(customSettings), layerIntraCluster.WithContext(customSettings), readsFrame, modifiesFrame, stripLits);
      }

      public ExpressionTranslator ReplaceLayer(Boogie.Expr layerArgument) {
        // different layer with same fuel amount.
        Contract.Requires(layerArgument != null);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, layerInterCluster.WithLayer(layerArgument), layerIntraCluster.WithLayer(layerArgument), readsFrame, modifiesFrame, stripLits);
      }

      public ExpressionTranslator WithNoLits() {
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);
        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, readsFrame, modifiesFrame, true);
      }

      public ExpressionTranslator LimitedFunctions(Function applyLimited_CurrentFunction, Boogie.Expr layerArgument) {
        Contract.Requires(applyLimited_CurrentFunction != null);
        Contract.Requires(layerArgument != null);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, /* layerArgument */ layerInterCluster, new FuelSetting(BoogieGenerator, 0, layerArgument), readsFrame, modifiesFrame, stripLits);
      }

      public ExpressionTranslator LayerOffset(int offset) {
        Contract.Requires(0 <= offset);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, layerInterCluster.Offset(offset), layerIntraCluster, readsFrame, modifiesFrame, stripLits);
      }

      public ExpressionTranslator DecreaseFuel(int offset) {
        Contract.Requires(0 <= offset);
        Contract.Ensures(Contract.Result<ExpressionTranslator>() != null);

        return CloneExpressionTranslator(this, BoogieGenerator, Predef, HeapExpr, This, applyLimited_CurrentFunction, layerInterCluster.Decrease(offset), layerIntraCluster, readsFrame, modifiesFrame, stripLits);
      }

      private static ExpressionTranslator CloneExpressionTranslator(ExpressionTranslator orig,
        BoogieGenerator boogieGenerator, PredefinedDecls predef, Boogie.Expr heap, string thisVar,
        Function applyLimited_CurrentFunction, FuelSetting layerInterCluster, FuelSetting layerIntraCluster, string readsFrame, string modifiesFrame, bool stripLits) {
        var et = new ExpressionTranslator(boogieGenerator, predef, heap, thisVar, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, orig.scope, readsFrame, modifiesFrame, stripLits, orig.selfCallAllowance);
        if (orig.oldEtran != null) {
          var etOld = new ExpressionTranslator(boogieGenerator, predef, orig.Old.HeapExpr, thisVar, applyLimited_CurrentFunction, layerInterCluster, layerIntraCluster, orig.scope, readsFrame, modifiesFrame, stripLits, orig.selfCallAllowance);
          etOld.oldEtran = etOld;
          et.oldEtran = etOld;
        }
        return et;
      }

      public Boogie.IdentifierExpr ReadsFrame(IOrigin tok) {
        Contract.Requires(tok != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>() != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>().Type != null);

        if (readsFrame == null) {
          throw new ArgumentException();
        }
        return Frame(tok, readsFrame);
      }

      public Boogie.IdentifierExpr ModifiesFrame(IOrigin tok) {
        Contract.Requires(tok != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>() != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>().Type != null);

        return Frame(tok, modifiesFrame);
      }

      private Boogie.IdentifierExpr Frame(IOrigin tok, string frameName) {
        Contract.Requires(tok != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>() != null);
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>().Type != null);

        Boogie.Type ty = new Boogie.MapType(tok, [], [Predef.RefType, Predef.FieldName(tok)], Boogie.Type.Bool);
        return new Boogie.IdentifierExpr(tok, frameName, ty);
      }

      public Boogie.IdentifierExpr ArbitraryBoxValue() {
        Contract.Ensures(Contract.Result<Boogie.IdentifierExpr>() != null);
        return new Boogie.IdentifierExpr(Token.NoToken, "$ArbitraryBoxValue", Predef.BoxType);
      }
      public Boogie.Expr ArbitraryValue(Type type) {
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);
        var bx = ArbitraryBoxValue();
        if (!ModeledAsBoxType(type)) {
          return BoogieGenerator.UnboxValue(Token.NoToken, bx, type);
        } else {
          return bx;
        }
      }

      public Expression GetSubstitutedBody(LetExpr e) {
        Contract.Requires(e != null);
        Contract.Requires(e.Exact);
        Contract.Assert(e.LHSs.Count == e.RHSs.Count);  // checked by resolution
        var substMap = new Dictionary<IVariable, Expression>();
        for (int i = 0; i < e.LHSs.Count; i++) {
          BoogieGenerator.AddCasePatternVarSubstitutions(e.LHSs[i], TrExpr(e.RHSs[i]), substMap);
        }
        return BoogieGenerator.Substitute(e.Body, null, substMap);
      }

      public Expr MaybeLit(Expr expr, Boogie.Type type) {
        return stripLits ? expr : BoogieGenerator.Lit(expr, type);
      }

      public Expr MaybeLit(Expr expr) {
        return stripLits ? expr : BoogieGenerator.Lit(expr);
      }

      /// <summary>
      /// Translates Dafny expression "expr" into a Boogie expression.  If the type of "expr" can be a boolean, then the
      /// token (source location) of the resulting expression is filled in (it wouldn't hurt if the token were always
      /// filled in, but it is really necessary for anything that may show up in a Boogie assert, since that location may
      /// then show up in an error message).
      /// </summary>
      public Boogie.Expr TrExpr(Expression expr) {
        Contract.Requires(expr != null);
        Contract.Requires(Predef != null);

        switch (expr) {
          case LiteralExpr literalExpr:
            return TranslateLiteralExpr(literalExpr);
          case ThisExpr:
            return new Bpl.IdentifierExpr(GetToken(expr), This, BoogieGenerator.TrType(expr.Type));
          case IdentifierExpr identifierExpr:
            return BoogieGenerator.TrVar(GetToken(identifierExpr), identifierExpr.Var);
          case BoogieWrapper wrapper:
            return wrapper.Expr;
          case BoogieFunctionCall call:
            return TranslateBoogieFunctionCall(call);
          case SetDisplayExpr displayExpr:
            return TranslateSetDisplayExpr(displayExpr);
          case MultiSetDisplayExpr displayExpr:
            return TranslateMultiSetDisplayExpr(displayExpr);
          case SeqDisplayExpr displayExpr:
            return TranslateSeqDisplayExpr(displayExpr);
          case MapDisplayExpr displayExpr:
            return TranslateMapDisplayExpr(displayExpr);
          case MemberSelectExpr selectExpr:
            return TranslateMemberSelectExpr(selectExpr);
          case SeqSelectExpr selectExpr:
            return TranslateSeqSelectExpr(selectExpr);
          case SeqUpdateExpr updateExpr:
            return TranslateSeqUpdateExpr(updateExpr);
          case MultiSelectExpr selectExpr:
            return TranslateMultiSelectExpr(selectExpr);
          case ApplyExpr applyExpr:
            return TranslateApplyExpr(applyExpr);
          case FunctionCallExpr callExpr:
            return TranslateFunctionCallExpr(callExpr);
          case DatatypeValue value:
            return TranslateDatatypeValue(value);
          case SeqConstructionExpr constructionExpr:
            return TranslateSeqConstructionExpr(constructionExpr);
          case MultiSetFormingExpr formingExpr:
            return TranslateMultisetFormingExpr(formingExpr);
          case OldExpr oldExpr: {
              return OldAt(oldExpr.AtLabel).TrExpr(oldExpr.Expr);
            }
          case UnchangedExpr unchangedExpr: {
              return BoogieGenerator.FrameCondition(GetToken(unchangedExpr), unchangedExpr.Frame, false, FrameExpressionUse.Unchanged, OldAt(unchangedExpr.AtLabel), this, this, true);
            }
          case UnaryOpExpr opExpr:
            return TranslateUnaryOpExpression(opExpr);
          case ConversionExpr conversionExpr: {
              return BoogieGenerator.ConvertExpression(GetToken(conversionExpr), TrExpr(conversionExpr.E), conversionExpr.E.Type, conversionExpr.ToType);
            }
          case TypeTestExpr testExpr: {
              return BoogieGenerator.GetSubrangeCheck(testExpr.Origin, TrExpr(testExpr.E), testExpr.E.Type, testExpr.ToType, testExpr.E, null, out var _) ?? Expr.True;
            }
          case BinaryExpr binaryExpr:
            return TranslateBinaryExpr(binaryExpr);
          case TernaryExpr ternaryExpr:
            return TranslateTernaryExpr(ternaryExpr);
          case LetExpr letExpr:
            return TrLetExpr(letExpr);
          case QuantifierExpr quantifierExpr:
            return TranslateQuantifierExpr(quantifierExpr);
          case SetComprehension comprehension:
            return TranslateSetComprehension(comprehension);
          case MapComprehension comprehension:
            return TranslateMapComprehension(comprehension);
          case LambdaExpr lambdaExpr:
            return TrLambdaExpr(lambdaExpr);
          case StmtExpr stmtExpr:
            return TrExpr(stmtExpr.E);
          case LemmaResultExpr lemmaResultExpr: {
              // L#bind#y(G), see LemmaBindingInfo
              var info = BoogieGenerator.GetLemmaBindingInfo(lemmaResultExpr.Lemma);
              var tok = GetToken(lemmaResultExpr);
              var formal = lemmaResultExpr.Out;
              var args = BoogieGenerator.LemmaBindingArguments(info, tok, lemmaResultExpr.TypeArgumentSubstitutionsWithParents(),
                lemmaResultExpr.Receiver, lemmaResultExpr.Args, this);
              var result = FunctionCall(tok, info.ResultFunctionName(lemmaResultExpr.OutIndex), BoogieGenerator.TrType(formal.Type), args);
              return BoogieGenerator.CondApplyUnbox(tok, result, formal.Type, lemmaResultExpr.Type);
            }
          case ITEExpr iteExpr:
            return TranslateIfThenElseExpr(iteExpr);
          case MatchExpr matchExpr:
            return TrExpr(DesugarMatchExpr(matchExpr));
          case DefaultValueExpression defaultValue:
            // The type of the wrapper is that of the formal parameter
            return BoogieGenerator.ConvertRepresentation(GetToken(defaultValue), TrExpr(defaultValue.ResolvedExpression),
              defaultValue.ResolvedExpression.Type, defaultValue.Type);
          case ConcreteSyntaxExpression expression:
            return TrExpr(expression.ResolvedExpression);
          case NestedMatchExpr nestedMatchExpr:
            return TrExpr(nestedMatchExpr.Flattened);
          case BoxingCastExpr castExpr:
            return BoogieGenerator.CondApplyBox(GetToken(castExpr), TrExpr(castExpr.E), castExpr.FromType, castExpr.ToType);
          case UnboxingCastExpr castExpr:
            return BoogieGenerator.CondApplyUnbox(GetToken(castExpr), TrExpr(castExpr.E), castExpr.FromType, castExpr.ToType);
          case DecreasesToExpr decreasesToExpr:
            return TranslateDecreasesToExpr(decreasesToExpr);
          case FieldLocation fieldLocation:
            return TranslateFieldLocation(expr, fieldLocation);
          case IndexFieldLocation indexFieldLocation:
            return GetArrayIndexFieldName(indexFieldLocation.Origin, indexFieldLocation.Indices.ToList());
          case LocalsObjectExpression:
            return Predef.Locals;
          default:
            Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected expression
        }
      }

      private Expr TranslateFieldLocation(Expression expr, FieldLocation fieldLocation) {
        var tok = GetToken(expr);
        if (fieldLocation.Field is SpecialField { EnclosingMethod: not null }) {
          Expr depthExpr = fieldLocation.AtCallSite ?
            FunctionCall(tok, "+", Boogie.Type.Int, Id(tok, "depth"), One(tok))
            : Id(tok, "depth");
          return FunctionCall(tok, "local_field", Predef.FieldName(tok),
            Id(tok, BoogieGenerator.GetField(fieldLocation.Field)),
            depthExpr
          );
        } else {
          return Id(tok, BoogieGenerator.GetField(fieldLocation.Field));
        }
      }

      private Expr TranslateIfThenElseExpr(ITEExpr iteExpr) {
        var g = RemoveLit(TrExpr(iteExpr.Test));
        var thn = BoogieGenerator.AdaptBoxing(iteExpr.Thn.Origin, BoogieGenerator.RemoveLit(TrExpr(iteExpr.Thn)), iteExpr.Thn.Type, iteExpr.Type);
        var els = BoogieGenerator.AdaptBoxing(iteExpr.Els.Origin, BoogieGenerator.RemoveLit(TrExpr(iteExpr.Els)), iteExpr.Els.Type, iteExpr.Type);
        return new NAryExpr(GetToken(iteExpr), new IfThenElse(GetToken(iteExpr)), new List<Boogie.Expr> { g, thn, els });
      }

      private Expr TranslateDecreasesToExpr(DecreasesToExpr decreasesToExpr) {
        var oldArray = decreasesToExpr.OldExpressions.ToArray();
        var newArray = decreasesToExpr.NewExpressions.ToArray();
        List<Expr> newExprs = [];
        List<Expr> oldExprs = [];
        List<Expression> newExprsDafny = [];
        List<Expression> oldExprsDafny = [];
        int N = Math.Min(oldArray.Length, newArray.Length);
        for (int i = 0; i < N; i++) {
          if (!BoogieGenerator.HasUndeterminedDecreasesOrder(oldArray[i].Type, newArray[i].Type) &&
              !BoogieGenerator.CompatibleDecreasesTypesForComparison(oldArray[i].Type, newArray[i].Type)) {
            N = i;
            break;
          }
          oldExprsDafny.Add(oldArray[i]);
          oldExprs.Add(TrExpr(oldArray[i]));
          newExprsDafny.Add(newArray[i]);
          newExprs.Add(TrExpr(newArray[i]));
        }

        bool endsWithWinningTopComparison = N == oldArray.Length && N < newArray.Length;
        var allowNoChange = decreasesToExpr.AllowNoChange || endsWithWinningTopComparison;
        List<IOrigin> toks = oldExprs.Zip(newExprs, (_, _) => (IOrigin)decreasesToExpr.Origin).ToList();
        var tailComparison = N == oldArray.Length &&
          (N < newArray.Length || decreasesToExpr.AllowNoChange && N == newArray.Length);
        var decreasesExpr = BoogieGenerator.UseConsistentDecreasesOrder
          ? BoogieGenerator.ConsistentDecreasesCheck(toks, newExprsDafny, oldExprsDafny, newExprs, oldExprs, tailComparison, true)
          : BoogieGenerator.DecreasesCheck(toks, null, newExprsDafny, oldExprsDafny, newExprs, oldExprs, null,
            null, allowNoChange, false, tailComparison);
        if (BoogieGenerator.UseConsistentDecreasesOrder) {
          // Simplification can return a shared Boolean literal, including when
          // there is no compatible prefix. Do not mutate its diagnostic token.
          if (decreasesExpr is Bpl.LiteralExpr { isBool: true } literal) {
            decreasesExpr = new Bpl.LiteralExpr(decreasesToExpr.Origin, literal.asBool);
          } else {
            decreasesExpr.tok = decreasesToExpr.Origin;
          }
        }
        return decreasesExpr;
      }

      private sealed record FiniteSetView(Expr CharacteristicMap, Expr SetValue);

      private FiniteSetView FiniteView(IOrigin tok, Expr characteristicMap) {
        return new FiniteSetView(characteristicMap,
          FunctionCall(tok, "Set#FromBoogieMap", Predef.SetType, characteristicMap));
      }

      private Expr WithFiniteViewAlias(IOrigin tok, FiniteSetView view, Func<FiniteSetView, Expr> body) {
        // A let alias is expanded before SMT pattern validation; a lifted map
        // factory can then expose interpreted captures (for example, an ite).
        // Quantify the alias and restrict it by equality to this exact source map.
        // This is equivalent to the let-bound instance, without an arbitrary-map
        // membership principle or a characteristic lambda inside any pattern.
        var mapVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$finiteMap#"), Predef.ISetType));
        var map = new Boogie.IdentifierExpr(tok, mapVar);
        var aliased = FiniteView(tok, map);
        return BplForall([mapVar], new Boogie.Trigger(tok, true, [aliased.SetValue]),
          BplImp(Boogie.Expr.Eq(map, view.CharacteristicMap), body(aliased)));
      }

      private Expr DefineFiniteSetView(IOrigin tok, FiniteSetView view) {
        return WithFiniteViewAlias(tok, view, aliased => DefineFiniteSetViewBound(tok, aliased));
      }

      private Expr DefineFiniteSetViewBound(IOrigin tok, FiniteSetView view) {
        var b = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$finite#"), Predef.BoxType));
        var element = new Boogie.IdentifierExpr(tok, b);
        var member = BoogieGenerator.IsSetMember(tok, view.SetValue, element, true);
        return BplForall([b], new Boogie.Trigger(tok, true, [member]),
          Boogie.Expr.Iff(member, Boogie.Expr.SelectTok(tok, view.CharacteristicMap, element)));
      }

      // The same source-domain relation is used for the key domain, all components
      // of the selected witness, and its defining choice property. Captures become
      // ordinary lambda arguments when Boogie lifts the relation.
      private Boogie.LambdaExpr BuildMapWitnessRelation(MapComprehension e, Expr key) {
        BoogieGenerator.CreateBoundVariables(e.BoundVars, out var witnesses, out var args);
        var subst = new Dictionary<IVariable, Expression>();
        var freeOfAlloc = FreeOfAlloc(e.BoundVars, e.Bounds);
        Boogie.Expr domain = Boogie.Expr.True;
        for (var i = 0; i < e.BoundVars.Count; i++) {
          var bv = e.BoundVars[i];
          subst.Add(bv, new BoogieWrapper(args[i], bv.Type));
          var where = BoogieGenerator.GetWhereClause(bv.Origin, args[i], bv.Type, this,
            freeOfAlloc == null || freeOfAlloc[i] ? NOALLOC : ISALLOC);
          if (where != null) {
            domain = BplAnd(domain, where);
          }
        }
        var range = TrExpr(BoogieGenerator.Substitute(e.Range, null, subst));
        var sourceKey = TrExpr(BoogieGenerator.Substitute(e.TermLeft, null, subst));
        var body = BplAnd(BplAnd(domain, range), Boogie.Expr.Eq(key,
          BoxIfNecessary(GetToken(e), sourceKey, e.TermLeft.Type)));
        return new Boogie.LambdaExpr(GetToken(e), [], witnesses, null, body);
      }

      private Boogie.MapType MapWitnessRelationType(MapComprehension e) {
        return new Boogie.MapType(GetToken(e), [],
          e.BoundVars.ConvertAll(bv => BoogieGenerator.TrType(bv.Type)), Boogie.Type.Bool);
      }

      private Boogie.LambdaExpr BuildMapWitnessFamily(MapComprehension e) {
        var tok = GetToken(e);
        var keyVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$familyKey#"), Predef.BoxType));
        var key = new Boogie.IdentifierExpr(tok, keyVar);
        return new Boogie.LambdaExpr(tok, [], [keyVar], null, BuildMapWitnessRelation(e, key));
      }

      private Expr BuildMapComprehensionKeys(MapComprehension e) {
        var tok = GetToken(e);
        var wVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$w#"), Predef.BoxType));
        var w = new Boogie.IdentifierExpr(tok, wVar);
        var freeOfAlloc = FreeOfAlloc(e.BoundVars, e.Bounds);
        Expr body;
        if (!e.IsGeneralMapComprehension) {
          var bv = e.BoundVars[0];
          var antecedent = BoogieGenerator.MkIsBox(w, bv.Type);
          if (freeOfAlloc != null && !freeOfAlloc[0]) {
            antecedent = BplAnd(antecedent, BoogieGenerator.MkIsAllocBox(w, bv.Type, HeapExpr));
          }
          var subst = new Dictionary<IVariable, Expression> {
            [bv] = new BoogieWrapper(BoogieGenerator.UnboxUnlessInherentlyBoxed(w, bv.Type), bv.Type)
          };
          body = BplAnd(antecedent, TrExpr(BoogieGenerator.Substitute(e.Range, null, subst)));
        } else {
          var relation = BuildMapWitnessRelation(e, w);
          // Source triggers must use the fresh witnesses bound by the relation.
          var subst = e.BoundVars.Select((bv, i) => new KeyValuePair<IVariable, Expression>(bv,
            new BoogieWrapper(new Boogie.IdentifierExpr(tok, relation.Dummies[i]), bv.Type)))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
          var triggers = options.Get(CommonOptionBag.MapComprehensionDomainTriggers)
            ? BoogieGenerator.TrTrigger(this, e.Attributes, tok, subst) : null;
          body = new Boogie.ExistsExpr(tok, relation.Dummies, triggers, relation.Body);
        }
        return new Boogie.LambdaExpr(tok, [], [wVar], TrAttributes(e.Attributes, "trigger"), body);
      }

      private FiniteSetView BuildMapComprehensionDomain(MapComprehension e) {
        return FiniteView(GetToken(e), BuildMapComprehensionKeys(e));
      }

      private Dictionary<IVariable, Expression> MapSelectedWitnesses(MapComprehension e,
        Expr relation, out List<Expr> projections) {
        var projectionFunctions = BoogieGenerator.GetMapComprehensionProjectionFunctions(e);
        projections = [];
        var subst = new Dictionary<IVariable, Expression>();
        for (var i = 0; i < e.BoundVars.Count; i++) {
          var projection = new Boogie.NAryExpr(GetToken(e),
            new Boogie.FunctionCall(projectionFunctions[i]), [relation]);
          projections.Add(projection);
          subst.Add(e.BoundVars[i], new BoogieWrapper(projection, e.BoundVars[i].Type));
        }
        return subst;
      }

      private sealed class MapWitnessSubstituter(Variable variable, Expr replacement) : Boogie.Duplicator {
        public override Expr VisitIdentifierExpr(Boogie.IdentifierExpr node) {
          // Translation precedes Boogie resolution: free identifiers need not
          // have declarations yet. Match only the fresh witness declaration.
          return ReferenceEquals(node.Decl, variable) ? replacement : base.VisitIdentifierExpr(node);
        }
      }

      private static IEnumerable<Expr> MapWitnessConjuncts(Expr expression) {
        if (expression is Boogie.NAryExpr { Fun: Boogie.BinaryOperator { Op: Boogie.BinaryOperator.Opcode.And } } conjunction) {
          return MapWitnessConjuncts(conjunction.Args[0]).Concat(MapWitnessConjuncts(conjunction.Args[1]));
        }
        return [expression];
      }

      private Expr MapWitnessInhabited(IOrigin tok, Boogie.LambdaExpr witness) {
        var remaining = witness.Dummies.ToList();
        var conjuncts = MapWitnessConjuncts(witness.Body).ToList();
        foreach (var variable in witness.Dummies) {
          for (var i = 0; i < conjuncts.Count; i++) {
            if (conjuncts[i] is not Boogie.NAryExpr { Fun: Boogie.BinaryOperator { Op: Boogie.BinaryOperator.Opcode.Eq } } equation) {
              continue;
            }
            Expr replacement = null;
            if (equation.Args[0] is Boogie.IdentifierExpr left && ReferenceEquals(left.Decl, variable)) {
              replacement = equation.Args[1];
            } else if (equation.Args[1] is Boogie.IdentifierExpr right && ReferenceEquals(right.Decl, variable)) {
              replacement = equation.Args[0];
            }
            if (replacement == null) {
              continue;
            }
            var uses = new VariableNameVisitor();
            uses.Visit(replacement);
            if (uses.Names.Contains(variable.Name)) {
              continue;
            }
            // exists x :: x == t && P(x) is P(t), when t is independent
            // of x. Keep every source type, subset, allocation, range, and key
            // conjunct; substitute by declaration identity to avoid capture.
            conjuncts.RemoveAt(i);
            var substituter = new MapWitnessSubstituter(variable, replacement);
            conjuncts = conjuncts.ConvertAll(conjunct => substituter.VisitExpr(conjunct));
            remaining.Remove(variable);
            break;
          }
        }
        var body = BplAnd(conjuncts);
        return remaining.Count == 0 ? body : new Boogie.ExistsExpr(tok, remaining, body);
      }

      private Expr MapTupleWitnessCandidate(MapComprehension e, Expr key, Boogie.LambdaExpr witness) {
        if (e.TermLeft.Resolved is not DatatypeValue { Ctor.EnclosingDatatype: TupleTypeDecl } tuple ||
            tuple.Arguments.Count != e.BoundVars.Count) {
          return null;
        }
        var indices = new List<int>();
        foreach (var argument in tuple.Arguments) {
          if (argument.Resolved is not IdentifierExpr identifier) {
            return null;
          }
          var index = e.BoundVars.FindIndex(variable => ReferenceEquals(variable, identifier.Var));
          if (index < 0 || indices.Contains(index)) {
            return null;
          }
          indices.Add(index);
        }
        // These are candidate witnesses, not inverse assumptions about the key.
        // Keep the complete original predicate, especially every source type,
        // subset, allocation, range, and canonical boxed-key conjunct.
        var candidate = witness.Body;
        var tupleValue = BoogieGenerator.UnboxUnlessInherentlyBoxed(key, e.TermLeft.Type);
        for (var position = 0; position < indices.Count; position++) {
          var index = indices[position];
          var destructor = tuple.Ctor.Destructors[position];
          var field = new Boogie.NAryExpr(GetToken(e),
            new Boogie.FunctionCall(BoogieGenerator.GetReadonlyField(destructor)), [tupleValue]);
          var value = BoogieGenerator.CondApplyUnbox(GetToken(e), field, destructor.Type, e.BoundVars[index].Type);
          candidate = new MapWitnessSubstituter(witness.Dummies[index], value).VisitExpr(candidate);
        }
        return candidate;
      }

      private Expr DefineMapSelectedWitnesses(MapComprehension e) {
        var tok = GetToken(e);
        var familyType = new Boogie.MapType(tok, [], [Predef.BoxType], MapWitnessRelationType(e));
        var familyVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$choiceFamily#"), familyType));
        var family = new Boogie.IdentifierExpr(tok, familyVar);
        var keyVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$key#"), Predef.BoxType));
        var key = new Boogie.IdentifierExpr(tok, keyVar);
        var relation = Boogie.Expr.SelectTok(tok, family, key);
        MapSelectedWitnesses(e, relation, out var projections);
        var witness = BuildMapWitnessRelation(e, key);
        var inhabited = MapWitnessInhabited(tok, witness);
        var tupleCandidate = MapTupleWitnessCandidate(e, key, witness);
        if (tupleCandidate != null) {
          // P(candidate) implies exists witnesses :: P(witnesses). Retain that
          // existential; this redundant disjunct only exposes its direct witness.
          inhabited = BplOr(inhabited, tupleCandidate);
        }
        var selected = Boogie.Expr.SelectTok(tok, relation, projections.ToArray());
        // The value uses this same relation family. Each projection access can
        // activate their joint choice fact, with no lambda inside the trigger.
        Boogie.Trigger triggers = null;
        foreach (var projection in projections.AsEnumerable().Reverse()) {
          triggers = new Boogie.Trigger(tok, true, [projection], triggers);
        }
        // Equality fixes the universally bound alias to this source family.
        // Unlike a let, this alias remains a variable in the final SMT pattern
        // even when lambda lifting puts conditional captures in the family term.
        var actualFamily = BuildMapWitnessFamily(e);
        var premise = BplAnd(Boogie.Expr.Eq(family, actualFamily), inhabited);
        return BplForall([familyVar, keyVar], triggers, BplImp(premise, selected));
      }

      private sealed class ScopedCollectionFactVisitor : Boogie.StandardVisitor {
        public bool Found { get; private set; }

        public override Expr VisitBinderExpr(Boogie.BinderExpr node) {
          // These aliases occur only in the guarded definitions emitted for a
          // source collection and its selected witnesses.
          Found |= node is Boogie.ForallExpr && node.Dummies.Any(variable =>
            variable.Name.StartsWith("$finiteMap#", StringComparison.Ordinal) ||
            variable.Name.StartsWith("$choiceFamily#", StringComparison.Ordinal));
          return base.VisitBinderExpr(node);
        }
      }

      private Expr AddFiniteComprehensionCanCallTrigger(ComprehensionExpr source,
        List<Tuple<Boogie.Variable, Boogie.Expr>> sourceBinders, Expr childFacts) {
        if (source is not (SetComprehension { Finite: true } or MapComprehension { Finite: true }) ||
            childFacts is not Boogie.ForallExpr { Triggers: null } quantified ||
            !options.AutoTriggers || Attributes.Contains(source.Attributes, "trigger") ||
            Attributes.Contains(source.Attributes, "autotriggers") ||
            Attributes.Contains(source.Attributes, "deleted-trigger") ||
            source.Bounds == null || source.Bounds.Count != source.BoundVars.Count) {
          return childFacts;
        }
        var facts = new ScopedCollectionFactVisitor();
        facts.Visit(quantified.Body);
        if (!facts.Found) {
          return childFacts;
        }
        var patterns = new List<Expr>();
        foreach (var variable in quantified.Dummies) {
          var index = sourceBinders.FindIndex(pair => ReferenceEquals(pair.Item1, variable));
          var nativeType = variable.TypedIdent.Type;
          if (index < 0 || !source.BoundVars[index].Type.IsNonempty || source.Bounds[index] == null ||
              !source.Bounds[index].Virtues.HasFlag(BoundedPool.PoolVirtues.Finite) ||
              (nativeType != Boogie.Type.Int && nativeType != Boogie.Type.Real && nativeType != Boogie.Type.Bool)) {
            return childFacts;
          }
          patterns.Add(BoogieGenerator.BoxForHeap(GetToken(source), new Boogie.IdentifierExpr(variable.tok, variable), source.BoundVars[index].Type));
        }
        // BplForallTrim has already retained exactly the needed binders and all
        // their type/empty-domain guards. A nested alias trigger cannot cover an
        // enclosing source binder whose capture was lifted as an expression
        // such as n+i. Canonical boxes let actual source witnesses activate the
        // unchanged guarded facts. Restrict the fallback to finite native bounds.
        quantified.Triggers = new Boogie.Trigger(GetToken(source), true, patterns);
        return quantified;
      }

      private Expr TranslateMapComprehension(MapComprehension e) {
        var tok = GetToken(e);
        var keys = BuildMapComprehensionKeys(e);
        var wVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$w#"), Predef.BoxType));
        var w = new Boogie.IdentifierExpr(tok, wVar);
        Dictionary<IVariable, Expression> subst;
        if (e.IsGeneralMapComprehension) {
          subst = MapSelectedWitnesses(e,
            Boogie.Expr.SelectTok(tok, BuildMapWitnessFamily(e), w), out _);
        } else {
          var bv = e.BoundVars[0];
          subst = new Dictionary<IVariable, Expression> {
            [bv] = new BoogieWrapper(BoogieGenerator.UnboxUnlessInherentlyBoxed(w, bv.Type), bv.Type)
          };
        }
        var value = TrExpr(BoogieGenerator.Substitute(e.Term, null, subst));
        var values = new Boogie.LambdaExpr(tok, [], [wVar], TrAttributes(e.Attributes, "trigger"),
          BoxIfNecessary(tok, value, e.Term.Type));
        return BoogieGenerator.FunctionCall(tok,
          e.Finite ? BuiltinFunction.MapGlue : BuiltinFunction.IMapGlue, null,
          e.Finite ? FiniteView(tok, keys).SetValue : keys, values,
          BoogieGenerator.TypeToTy(e.Type));
      }

      private Expr TranslateSetComprehension(SetComprehension comprehension) {
        var characteristicMap = BuildSetComprehensionMap(comprehension);
        return comprehension.Finite ? FiniteView(GetToken(comprehension), characteristicMap).SetValue : characteristicMap;
      }

      private FiniteSetView BuildSetComprehensionView(SetComprehension comprehension) {
        return FiniteView(GetToken(comprehension), BuildSetComprehensionMap(comprehension));
      }

      private Expr BuildSetComprehensionMap(SetComprehension comprehension) {
        var e = comprehension;
        List<bool> freeOfAlloc = FreeOfAlloc(e.BoundVars, e.Bounds);

        // Translate "set xs | R :: T" into:
        //     Set#FromBoogieMap(lambda y: BoxType :: (exists xs :: CorrectType(xs) && R && y==Box(T)))
        // or if "T" is "xs", then:
        //     Set#FromBoogieMap(lambda y: BoxType :: CorrectType(y) && R[xs := Unbox(y)])
        // where Set#FromBoogieMap is omitted for iset.
        // Boogie lifts this characteristic map. Only the common source permission
        // path defines its finite image; there is no arbitrary-map preservation axiom.
        var yVar = new Boogie.BoundVariable(GetToken(comprehension), new Boogie.TypedIdent(GetToken(comprehension), BoogieGenerator.CurrentIdGenerator.FreshId("$y#"), Predef.BoxType));
        Boogie.Expr y = new Boogie.IdentifierExpr(GetToken(comprehension), yVar);
        Boogie.Expr lbody;
        if (e.TermIsSimple) {
          var bv = e.BoundVars[0];
          // lambda y: BoxType :: CorrectType(y) && R[xs := yUnboxed]
          Boogie.Expr typeAntecedent = BoogieGenerator.MkIsBox(new Boogie.IdentifierExpr(GetToken(comprehension), yVar), bv.Type);
          if (freeOfAlloc != null && !freeOfAlloc[0]) {
            var isAlloc = BoogieGenerator.MkIsAllocBox(new Boogie.IdentifierExpr(GetToken(comprehension), yVar), bv.Type, HeapExpr);
            typeAntecedent = BplAnd(typeAntecedent, isAlloc);
          }
          var yUnboxed = BoogieGenerator.UnboxUnlessInherentlyBoxed(new Boogie.IdentifierExpr(GetToken(comprehension), yVar), bv.Type);
          var range = BoogieGenerator.Substitute(e.Range, bv, new BoogieWrapper(yUnboxed, bv.Type));
          lbody = BplAnd(typeAntecedent, TrExpr(range));
        } else {
          // lambda y: BoxType :: (exists xs :: CorrectType(xs) && R && y==Box(T))
          List<Variable> bvars = [];
          Boogie.Expr typeAntecedent = TrBoundVariables(e.BoundVars, bvars, null, freeOfAlloc);

          var eq = Boogie.Expr.Eq(y, BoxIfNecessary(GetToken(comprehension), TrExpr(e.Term), e.Term.Type));
          var ebody = BplAnd(BplAnd(typeAntecedent, TrExpr(e.Range)), eq);
          var triggers = BoogieGenerator.TrTrigger(this, e.Attributes, GetToken(e));
          lbody = new Boogie.ExistsExpr(GetToken(comprehension), bvars, triggers, ebody);
        }
        Boogie.QKeyValue kv = TrAttributes(e.Attributes, "trigger");
        var lambda = new Boogie.LambdaExpr(GetToken(comprehension), [], [yVar], kv, lbody);
        return lambda;
      }

      // The finiteness witness of a reference collection: one good heap whose finite
      // allocation universe contains it. The premise does not mention the heap at
      // hand, so the definition it guards holds in every heap, good or not.
      private Expr AllocatedInSomeGoodHeap(IOrigin tok, Func<Expr, Expr> allocatedIn) {
        var heapVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$finiteHeap#"), Predef.HeapType));
        var heap = new Boogie.IdentifierExpr(tok, heapVar);
        var allocated = allocatedIn(heap);
        return new Boogie.ExistsExpr(tok, [heapVar], BplAnd(
          BoogieGenerator.FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, heap), allocated));
      }

      private Expr DefineSourceFiniteImage(ComprehensionExpr e, FiniteSetView view, Type imageType) {
        var tok = GetToken(e);
        return WithFiniteViewAlias(tok, view, aliased => {
          var allWitnessesFinite = BoundedPool.MissingBounds(e.BoundVars, e.Bounds,
            BoundedPool.PoolVirtues.Finite).Count == 0;
          Expr support = Boogie.Expr.True;
          if (allWitnessesFinite) {
            if (e.Bounds.Any(pool => pool is ExplicitAllocatedBoundedPool)) {
              support = HeapExpr == null ? Boogie.Expr.False :
                BoogieGenerator.FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, HeapExpr);
            }
          } else if (imageType.MayInvolveReferences) {
            // Finite reference/image-carrier admission is relative to one finite
            // allocation universe. Source call permissions alone do not establish
            // this for arbitrary unallocated captures. Keep the actual predicate
            // unchanged and require a uniform allocated image as a premise.
            support = AllocatedInSomeGoodHeap(tok, heap => {
              var elementVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
                BoogieGenerator.CurrentIdGenerator.FreshId("$finiteImage#"), Predef.BoxType));
              var element = new Boogie.IdentifierExpr(tok, elementVar);
              var selected = Boogie.Expr.SelectTok(tok, aliased.CharacteristicMap, element);
              var allocated = BoogieGenerator.MkIsAllocBox(element, imageType, heap);
              return BplForall([elementVar], new Boogie.Trigger(tok, true, [selected]),
                BplImp(selected, allocated));
            });
          }
          return BplImp(support, DefineFiniteSetViewBound(tok, aliased));
        });
      }

      public Expr FiniteCollectionDefinition(ComprehensionExpr e) {
        return e switch {
          SetComprehension { Finite: true } set =>
            DefineSourceFiniteImage(set, BuildSetComprehensionView(set), set.Type.NormalizeToAncestorType().AsSetType.Arg),
          MapComprehension { Finite: true } map =>
            DefineSourceFiniteImage(map, BuildMapComprehensionDomain(map), map.Type.NormalizeToAncestorType().AsMapType.Domain),
          _ => Boogie.Expr.True
        };
      }

      private Expr TranslateQuantifierExpr(QuantifierExpr quantifierExpr) {
        QuantifierExpr e = quantifierExpr;

        if (e.SplitQuantifier != null) {
          return TrExpr(e.SplitQuantifierExpression);
        } else {
          List<Variable> bvars = [];
          var bodyEtran = this;
          if (e is ExistsExpr && BoogieGenerator.stmtContext == StmtType.ASSERT && BoogieGenerator.adjustFuelForExists) {
            // assert exists need decrease fuel by 1
            bodyEtran = bodyEtran.DecreaseFuel(1);
            // set adjustFuelForExists to false so that we don't keep decrease the fuel in cases like the expr below.
            // assert exists p:int :: exists t:T :: ToInt(t) > 0;
            BoogieGenerator.adjustFuelForExists = false;
          } else if (e is ExistsExpr && BoogieGenerator.stmtContext == StmtType.ASSUME && BoogieGenerator.adjustFuelForExists) {
            // assume exists need increase fuel by 1
            bodyEtran = bodyEtran.LayerOffset(1);
            BoogieGenerator.adjustFuelForExists = false;
          }

          Boogie.Expr antecedent = Boogie.Expr.True;

          List<bool> freeOfAlloc = FreeOfAlloc(e.BoundVars, e.Bounds);
          antecedent = BplAnd(antecedent, bodyEtran.TrBoundVariables(e.BoundVars, bvars, null, freeOfAlloc)); // initHeapForAllStmt

          Boogie.QKeyValue kv = TrAttributes(e.Attributes, "trigger");
          Boogie.Trigger tr = BoogieGenerator.TrTrigger(bodyEtran, e.Attributes, GetToken(e), bvars, null, null);

          if (e.Range != null) {
            antecedent = BplAnd(antecedent, bodyEtran.TrExpr(e.Range));
          }
          Boogie.Expr body = bodyEtran.TrExpr(e.Term);

          if (e is ForallExpr) {
            return new Boogie.ForallExpr(GetToken(quantifierExpr), [], bvars, kv, tr, BplImp(antecedent, body));
          } else {
            Contract.Assert(e is ExistsExpr);
            return new Boogie.ExistsExpr(GetToken(quantifierExpr), [], bvars, kv, tr, BplAnd(antecedent, body));
          }
        }
      }

      private Expr TranslateTernaryExpr(TernaryExpr ternaryExpr) {
        var e = ternaryExpr;
        var e0 = TrExpr(e.E0);
        if (!(e.E0.Type.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) &&
              NewtypeOperationView.IsOrdinal(e.E0.Type))) {
          e0 = FunctionCall(e0.tok, "ORD#FromNat", Predef.BigOrdinalType, e0);
        }
        var e1 = TrExpr(e.E1);
        var e2 = TrExpr(e.E2);
        switch (e.Op) {
          case TernaryExpr.Opcode.PrefixEqOp:
          case TernaryExpr.Opcode.PrefixNeqOp:
            var e1type = NewtypeOperationView.CoDatatypeType(e.E1.Type, options.Get(CommonOptionBag.ExtendedNewtypeBases));
            var e2type = NewtypeOperationView.CoDatatypeType(e.E2.Type, options.Get(CommonOptionBag.ExtendedNewtypeBases));
            var cot = e1type.AsCoDatatype;
            Contract.Assert(cot != null);  // the argument types of prefix equality (and prefix disequality) are codatatypes
            var r = BoogieGenerator.CoEqualCall(cot, e1type.TypeArgs, e2type.TypeArgs, e0, this.layerInterCluster.LayerN((int)FuelSetting.FuelAmount.HIGH), e1, e2);
            if (e.Op == TernaryExpr.Opcode.PrefixEqOp) {
              return r;
            } else {
              return Boogie.Expr.Unary(GetToken(ternaryExpr), UnaryOperator.Opcode.Not, r);
            }
          default:
            Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected ternary expression
        }
      }

      private Expr TranslateUnaryOpExpression(UnaryOpExpr opExpr) {
        var e = opExpr;
        Boogie.Expr arg = TrExpr(e.E);
        switch (e.ResolvedOp) {
          case UnaryOpExpr.ResolvedOpcode.Lit:
            return MaybeLit(arg);
          case UnaryOpExpr.ResolvedOpcode.BVNot:
            var bvWidth = opExpr.Type.NormalizeToAncestorType().AsBitVectorType.Width;
            var bvType = BoogieGenerator.BplBvType(bvWidth);
            Boogie.Expr r = FunctionCall(GetToken(opExpr), "not_bv" + bvWidth, bvType, arg);
            if (BoogieGenerator.IsLit(arg)) {
              r = MaybeLit(r, bvType);
            }
            return r;
          case UnaryOpExpr.ResolvedOpcode.BoolNot:
            return Boogie.Expr.Unary(GetToken(opExpr), UnaryOperator.Opcode.Not, arg);
          case UnaryOpExpr.ResolvedOpcode.SeqLength:
            Contract.Assert(e.E.Type.NormalizeToAncestorType() is SeqType);
            return BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.SeqLength, null, arg);
          case UnaryOpExpr.ResolvedOpcode.SetCard:
            Contract.Assert(e.E.Type.NormalizeToAncestorType() is SetType { Finite: true });
            return BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.SetCard, null, arg);
          case UnaryOpExpr.ResolvedOpcode.MultiSetCard:
            Contract.Assert(e.E.Type.NormalizeToAncestorType() is MultiSetType);
            return BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.MultiSetCard, null, arg);
          case UnaryOpExpr.ResolvedOpcode.MapCard:
            Contract.Assert(e.E.Type.NormalizeToAncestorType() is MapType { Finite: true });
            return BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.MapCard, null, arg);
          case UnaryOpExpr.ResolvedOpcode.Fresh:
            var freshLabel = ((FreshExpr)e).AtLabel;
            var eeType = e.E.Type.NormalizeToAncestorType();
            if (eeType is SetType setType) {
              // generate:  (forall $o: ref :: { $o != null } X[Box($o)] ==> $o != null) &&
              //            (forall $o: ref :: { X[Box($o)] } X[Box($o)] ==> !old($Heap)[$o,alloc])
              // OR, if X[Box($o)] is rewritten into smaller parts, use the less good trigger old($Heap)[$o,alloc]
              Boogie.Variable oVar = new Boogie.BoundVariable(GetToken(opExpr), new Boogie.TypedIdent(GetToken(opExpr), "$o", Predef.RefType));
              Boogie.Expr o = new Boogie.IdentifierExpr(GetToken(opExpr), oVar);
              Boogie.Expr oNotNull = Boogie.Expr.Neq(o, Predef.Null);
              Boogie.Expr oInSet = TrInSet(GetToken(opExpr), o, e.E, setType.Arg, setType.Finite, true, out var performedInSetRewrite);
              Boogie.Expr oNotFresh = OldAt(freshLabel).IsAlloced(GetToken(opExpr), o);
              Boogie.Expr oIsFresh = Boogie.Expr.Not(oNotFresh);
              Boogie.Expr notNullBody = BplImp(oInSet, oNotNull);
              Boogie.Expr freshBody = BplImp(oInSet, oIsFresh);
              var notNullTrigger = BplTrigger(oNotNull);
              var notNullPred = new Boogie.ForallExpr(GetToken(opExpr), [oVar], notNullTrigger, notNullBody);
              var freshTrigger = BplTrigger(performedInSetRewrite ? oNotFresh : oInSet);
              var freshPred = new Boogie.ForallExpr(GetToken(opExpr), [oVar], freshTrigger, freshBody);
              return BplAnd(notNullPred, freshPred);
            } else if (eeType is SeqType) {
              // generate:  (forall $i: int :: 0 <= $i && $i < Seq#Length(X) ==> Unbox(Seq#Index(X,$i)) != null && !old($Heap)[Unbox(Seq#Index(X,$i)),alloc])
              Boogie.Variable iVar = new Boogie.BoundVariable(GetToken(opExpr), new Boogie.TypedIdent(GetToken(opExpr), "$i", Boogie.Type.Int));
              Boogie.Expr i = new Boogie.IdentifierExpr(GetToken(opExpr), iVar);
              Boogie.Expr iBounds = BoogieGenerator.InSeqRange(GetToken(opExpr), i, Type.Int, TrExpr(e.E), true, null, false);
              Boogie.Expr XsubI = BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.SeqIndex, Predef.RefType, TrExpr(e.E), i);
              XsubI = BoogieGenerator.FunctionCall(GetToken(opExpr), BuiltinFunction.Unbox, Predef.RefType, XsubI);
              Boogie.Expr oNotFresh = OldAt(freshLabel).IsAlloced(GetToken(opExpr), XsubI);
              Boogie.Expr oIsFresh = Boogie.Expr.Not(oNotFresh);
              Boogie.Expr xsubiNotNull = Boogie.Expr.Neq(XsubI, Predef.Null);
              Boogie.Expr body = BplImp(iBounds, BplAnd(xsubiNotNull, oIsFresh));
              //TRIGGERS: Does this make sense? dafny0\SmallTests
              // BROKEN // NEW_TRIGGER
              //TRIG (forall $i: int :: 0 <= $i && $i < Seq#Length(Q#0) && $Unbox(Seq#Index(Q#0, $i)): ref != null ==> !read(old($Heap), $Unbox(Seq#Index(Q#0, $i)): ref, alloc))
              return new Boogie.ForallExpr(GetToken(opExpr), [iVar], body);
            } else {
              // generate:  x != null && !old($Heap)[x]
              Boogie.Expr oNull = Boogie.Expr.Neq(TrExpr(e.E), Predef.Null);
              Boogie.Expr oIsFresh = Boogie.Expr.Not(OldAt(freshLabel).IsAlloced(GetToken(opExpr), TrExpr(e.E)));
              return Boogie.Expr.Binary(GetToken(opExpr), BinaryOperator.Opcode.And, oNull, oIsFresh);
            }
          case UnaryOpExpr.ResolvedOpcode.Allocated:
            // Translate with $IsAllocBox, even if it requires boxing the argument. This has the effect of giving
            // both the $IsAllocBox and $IsAlloc forms, because the axioms that connects these two is triggered
            // by $IsAllocBox.
            return options.Get(CommonOptionBag.ConsistentObligationChecks)
              ? BoogieGenerator.ExplicitAllocationPredicate(e.E.Origin, TrExpr(e.E), e.E.Type, HeapExpr)
              : BoogieGenerator.MkIsAllocBox(BoxIfNecessary(e.E.Origin, TrExpr(e.E), e.E.Type), e.E.Type, HeapExpr);
          case UnaryOpExpr.ResolvedOpcode.Assigned:
            string name = null;
            switch (e.E.Resolved) {
              case IdentifierExpr ie:
                name = ie.Var.UniqueName;
                break;
              case MemberSelectExpr { Member: Field field } mse:
                if (BoogieGenerator.inBodyInitContext && Expression.AsThis(mse.Obj) != null) {
                  name = BoogieGenerator.SurrogateName(field);
                }
                break;
            }

            if (name != null && BoogieGenerator.DefiniteAssignmentTrackers.TryGetValue(name, out var defass)) {
              return defass;
            }
            // Without a tracker, no definite-assignment check covers e.E, so it counts as assigned
            return Expr.True;
          default:
            Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected unary expression
        }
      }

      private Expr TranslateMultisetFormingExpr(MultiSetFormingExpr formingExpr) {
        MultiSetFormingExpr e = formingExpr;
        var eType = e.E.Type.NormalizeToAncestorType();
        if (eType is SetType setType) {
          return BoogieGenerator.FunctionCall(GetToken(formingExpr), BuiltinFunction.MultiSetFromSet, BoogieGenerator.TrType(setType.Arg), TrExpr(e.E));
        } else if (eType is SeqType seqType) {
          return BoogieGenerator.FunctionCall(GetToken(formingExpr), BuiltinFunction.MultiSetFromSeq, BoogieGenerator.TrType(seqType.Arg), TrExpr(e.E));
        } else {
          Contract.Assert(false); throw new Cce.UnreachableException();
        }
      }

      private Expr TranslateSeqConstructionExpr(SeqConstructionExpr constructionExpr) {
        var e = constructionExpr;
        var eType = e.Type.NormalizeToAncestorType().AsSeqType.Arg.NormalizeExpand();
        var initalizerHeap = e.Initializer.Type.IsArrowType ? HeapExprForArrow(e.Initializer.Type) : HeapExpr;
        return FunctionCall(GetToken(constructionExpr), "Seq#Create", Predef.SeqType,
          BoogieGenerator.TypeToTy(eType),
          initalizerHeap,
          TrExpr(e.N),
          TrExpr(e.Initializer));
      }

      private Expr TranslateDatatypeValue(DatatypeValue value) {
        DatatypeValue dtv = value;
        Contract.Assert(dtv.Ctor != null);  // since dtv has been successfully resolved
        List<Boogie.Expr> args = [];

        bool argsAreLit = true;
        for (int i = 0; i < dtv.Arguments.Count; i++) {
          Expression arg = dtv.Arguments[i];
          Type t = dtv.Ctor.Formals[i].Type;
          var bArg = TrExpr(arg);
          argsAreLit = argsAreLit && BoogieGenerator.IsLit(bArg);
          args.Add(BoogieGenerator.AdaptBoxing(GetToken(value), bArg, Cce.NonNull(arg.Type), t));
        }
        Boogie.IdentifierExpr id = new Boogie.IdentifierExpr(GetToken(dtv), dtv.Ctor.FullName, Predef.DatatypeType);
        Boogie.Expr ret = new Boogie.NAryExpr(GetToken(dtv), new Boogie.FunctionCall(id), args);
        if (argsAreLit) {
          // If all arguments are Lit, so is the whole expression
          ret = MaybeLit(ret, Predef.DatatypeType);
        }
        return ret;
      }

      private Expr TranslateFunctionCallExpr(FunctionCallExpr callExpr) {
        FunctionCallExpr e = callExpr;
        if (e.Function is SpecialFunction) {
          return TrExprSpecialFunctionCall(e);
        } else {
          Boogie.Expr layerArgument;
          Boogie.Expr revealArgument;
          var etran = this;
          if (e.Function.ContainsQuantifier && BoogieGenerator.stmtContext == StmtType.ASSUME && BoogieGenerator.adjustFuelForExists) {
            // we need to increase fuel functions that contain quantifier expr in the assume context.
            etran = etran.LayerOffset(1);
            BoogieGenerator.adjustFuelForExists = false;
          }
          if (e.Function.IsFuelAware()) {
            Statistics_CustomLayerFunctionCount++;
            ModuleDefinition module = e.Function.EnclosingClass.EnclosingModuleDefinition;
            if (etran.applyLimited_CurrentFunction != null &&
                etran.layerIntraCluster != null &&
                ModuleDefinition.InSameSCC(e.Function, applyLimited_CurrentFunction)) {
              layerArgument = etran.layerIntraCluster.GetFunctionFuel(e.Function);
            } else {
              layerArgument = etran.layerInterCluster.GetFunctionFuel(e.Function);
            }
          } else {
            layerArgument = null;
          }

          if (e.Function.IsOpaque || e.Function.IsMadeImplicitlyOpaque(options)) {
            revealArgument = BoogieGenerator.GetRevealConstant(e.Function);
          } else {
            revealArgument = null;
          }

          var ty = BoogieGenerator.TrType(e.Type);
          var id = new Boogie.IdentifierExpr(GetToken(e), e.Function.FullSanitizedName, ty);

          var args = FunctionInvocationArguments(e, layerArgument, revealArgument, false, out var argsAreLit);
          Expr result = options.Get(CommonOptionBag.ConsistentObligationChecks) &&
            e.Function.Name == "requires" && e.Function.EnclosingClass is ArrowTypeDecl arrow
              ? BoogieGenerator.HigherOrderRequirement(GetToken(e), arrow.Arity, args)
              : new Boogie.NAryExpr(GetToken(e), new Boogie.FunctionCall(id), args);
          result = BoogieGenerator.CondApplyUnbox(GetToken(e), result, e.Function.ResultType, e.Type);

          bool callIsLit = argsAreLit
                           && BoogieGenerator.FunctionBodyIsAvailable(e.Function, BoogieGenerator.currentModule, BoogieGenerator.currentScope)
                           && !e.Function.Reads.Expressions.Any(); // Function could depend on external values
          if (callIsLit) {
            result = MaybeLit(result, ty);
          }

          return result;
        }
      }

      private Expr TranslateLiteralExpr(LiteralExpr literalExpr) {
        LiteralExpr e = literalExpr;
        if (e.Value == null) {
          return Predef.Null;
        } else if (e.Value is bool) {
          return MaybeLit(new Boogie.LiteralExpr(GetToken(e), (bool)e.Value));
        } else if (e is CharLiteralExpr) {
          // we expect e.Value to be a string representing exactly one char
          Boogie.Expr rawElement = null;  // assignment to please compiler's definite assignment rule
          foreach (var ch in Util.UnescapedCharacters(options, (string)e.Value, false)) {
            Contract.Assert(rawElement == null);  // we should get here only once
            rawElement = BoogieGenerator.FunctionCall(GetToken(literalExpr), BuiltinFunction.CharFromInt, null, Boogie.Expr.Literal(ch));
          }
          Contract.Assert(rawElement != null);  // there should have been an iteration of the loop above
          return MaybeLit(rawElement, Predef.CharType);
        } else if (e is StringLiteralExpr) {
          var str = (StringLiteralExpr)e;
          Boogie.Expr seq = BoogieGenerator.FunctionCall(GetToken(literalExpr), BuiltinFunction.SeqEmpty, Predef.BoxType);
          foreach (var ch in Util.UnescapedCharacters(options, (string)e.Value, str.IsVerbatim)) {
            var rawElement = BoogieGenerator.FunctionCall(GetToken(literalExpr), BuiltinFunction.CharFromInt, null, Boogie.Expr.Literal(ch));
            Boogie.Expr elt = BoxIfNecessary(GetToken(literalExpr), rawElement, Type.Char);
            seq = BoogieGenerator.FunctionCall(GetToken(literalExpr), BuiltinFunction.SeqBuild, Predef.BoxType, seq, elt);
          }
          return MaybeLit(seq, BoogieGenerator.TrType(new SeqType(Type.Char)));
        } else if (e.Value is BigInteger) {
          var n = Microsoft.BaseTypes.BigNum.FromBigInt((BigInteger)e.Value);
          if (e.Type.NormalizeToAncestorType() is BitvectorType bitvectorType) {
            return MaybeLit(BoogieGenerator.BplBvLiteralExpr(GetToken(e), n, bitvectorType));
          } else if (e.Type.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) &&
                   NewtypeOperationView.IsOrdinal(e.Type)) {
            var fromNat = FunctionCall(GetToken(literalExpr), "ORD#FromNat", Predef.BigOrdinalType, Boogie.Expr.Literal(n));
            return MaybeLit(fromNat, Predef.BigOrdinalType);
          } else {
            return MaybeLit(Boogie.Expr.Literal(n));
          }
        } else if (e.Value is BaseTypes.BigDec) {
          return MaybeLit(Boogie.Expr.Literal((BaseTypes.BigDec)e.Value));
        } else {
          Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected literal
        }
      }

      private Expr TranslateSeqDisplayExpr(SeqDisplayExpr displayExpr) {
        SeqDisplayExpr e = displayExpr;
        // Note: a LiteralExpr(string) is really another kind of SeqDisplayExpr
        Boogie.Expr s = BoogieGenerator.FunctionCall(GetToken(displayExpr), BuiltinFunction.SeqEmpty, Predef.BoxType);
        var isLit = true;
        foreach (Expression ee in e.Elements) {
          var rawElement = TrExpr(ee);
          isLit = isLit && BoogieGenerator.IsLit(rawElement);
          Boogie.Expr elt = BoxIfNecessary(GetToken(displayExpr), rawElement, ee.Type);
          s = BoogieGenerator.FunctionCall(GetToken(displayExpr), BuiltinFunction.SeqBuild, Predef.BoxType, s, elt);
        }
        if (isLit) {
          // Lit-lifting: All elements are lit, so the sequence is Lit too
          s = MaybeLit(s, Predef.BoxType);
        }
        return s;
      }

      private Expr TranslateSeqSelectExpr(SeqSelectExpr selectExpr) {
        SeqSelectExpr e = selectExpr;
        Boogie.Expr seq = TrExpr(e.Seq);
        var seqType = e.Seq.Type.NormalizeToAncestorType();
        Type elmtType = null;
        Type domainType = null;
        Contract.Assert(seqType != null);  // the expression has been successfully resolved
        if (seqType.IsArrayType) {
          domainType = Type.Int;
          elmtType = UserDefinedType.ArrayElementType(seqType);
        } else if (seqType is SeqType) {
          domainType = Type.Int;
          elmtType = ((SeqType)seqType).Arg;
        } else if (seqType is MapType) {
          domainType = ((MapType)seqType).Domain;
          elmtType = ((MapType)seqType).Range;
        } else if (seqType is MultiSetType) {
          domainType = ((MultiSetType)seqType).Arg;
          elmtType = Type.Int;
        } else { Contract.Assert(false); }
        Boogie.Type elType = BoogieGenerator.TrType(elmtType);
        Boogie.Type dType = BoogieGenerator.TrType(domainType);
        Boogie.Expr e0 = e.E0 == null ? null : TrExpr(e.E0);
        // Sequence and array positions are integers; map keys and multiset elements retain
        // their declared type, as in updates, displays and membership.
        var e0Type = domainType;
        if (e0 != null && (seqType is MapType or MultiSetType
              ? e.E0.Type.IsBitVectorType && !options.Get(CommonOptionBag.BitvectorMapKeys)
              : BoogieGenerator.CachedAncestorType(e.E0.Type).IsBitVectorType)) {
          e0 = BoogieGenerator.ConvertExpression(GetToken(e.E0), e0, e.E0.Type, Type.Int);
        } else if (e0 != null && seqType is (MapType or MultiSetType)) {
          e0Type = e.E0.Type;
        }
        Boogie.Expr e1 = e.E1 == null ? null : TrExpr(e.E1);
        if (e1 != null && BoogieGenerator.CachedAncestorType(e.E1.Type).IsBitVectorType) {
          e1 = BoogieGenerator.ConvertExpression(GetToken(e.E1), e1, e.E1.Type, Type.Int);
        }
        if (e.SelectOne) {
          Contract.Assert(e1 == null);
          Boogie.Expr x;
          if (seqType.IsArrayType) {
            Boogie.Expr fieldName = BoogieGenerator.FunctionCall(GetToken(selectExpr), BuiltinFunction.IndexField, null, e0);
            x = BoogieGenerator.ReadHeap(GetToken(selectExpr), HeapExpr, TrExpr(e.Seq), fieldName);
          } else if (seqType is SeqType) {
            x = BoogieGenerator.FunctionCall(GetToken(selectExpr), BuiltinFunction.SeqIndex, Predef.BoxType, seq, e0);
          } else if (seqType is MapType) {
            bool finite = ((MapType)seqType).Finite;
            var f = finite ? BuiltinFunction.MapElements : BuiltinFunction.IMapElements;
            x = BoogieGenerator.FunctionCall(GetToken(selectExpr), f, finite ? Predef.MapType : Predef.IMapType, seq);
            x = Boogie.Expr.Select(x, BoxIfNecessary(GetToken(e), e0, e0Type));
          } else if (seqType is MultiSetType) {
            x = BoogieGenerator.MultisetMultiplicity(GetToken(selectExpr), TrExpr(e.Seq), BoxIfNecessary(GetToken(selectExpr), e0, e0Type));
          } else { Contract.Assert(false); x = null; }
          if (!ModeledAsBoxType(elmtType) && !(seqType is MultiSetType)) {
            x = BoogieGenerator.UnboxValue(GetToken(selectExpr), x, elmtType);
          }
          return x;
        } else {
          if (seqType.IsArrayType) {
            seq = BoogieGenerator.FunctionCall(GetToken(selectExpr), BuiltinFunction.SeqFromArray, elType, HeapExpr, seq);
          }
          var isLit = BoogieGenerator.IsLit(seq);
          if (e1 != null) {
            isLit = isLit && BoogieGenerator.IsLit(e1);
            seq = BoogieGenerator.FunctionCall(GetToken(selectExpr), BuiltinFunction.SeqTake, elType, seq, e1);
          }
          if (e0 != null) {
            isLit = isLit && BoogieGenerator.IsLit(e0);
            seq = BoogieGenerator.FunctionCall(GetToken(selectExpr), BuiltinFunction.SeqDrop, elType, seq, e0);
          }
          // if e0 == null && e1 == null, then we have the identity operation seq[..] == seq;
          if (isLit && (e0 != null || e1 != null)) {
            // Lit-lift the expression
            seq = MaybeLit(seq, BoogieGenerator.TrType(selectExpr.Type));
          }
          return seq;
        }
      }

      private Expr TranslateSeqUpdateExpr(SeqUpdateExpr updateExpr) {
        SeqUpdateExpr e = updateExpr;
        Boogie.Expr seq = TrExpr(e.Seq);
        var seqType = e.Seq.Type.NormalizeToAncestorType();
        if (seqType is SeqType) {
          Boogie.Expr index = TrExpr(e.Index);
          index = BoogieGenerator.ConvertExpression(GetToken(e.Index), index, e.Index.Type, Type.Int);
          Boogie.Expr val = BoxIfNecessary(GetToken(updateExpr), TrExpr(e.Value), e.Value.Type);
          return BoogieGenerator.FunctionCall(GetToken(updateExpr), BuiltinFunction.SeqUpdate, Predef.BoxType, seq, index, val);
        } else if (seqType is MapType) {
          MapType mt = (MapType)seqType;
          Boogie.Type maptype = mt.Finite ? Predef.MapType : Predef.IMapType;
          Boogie.Expr index = BoxIfNecessary(GetToken(updateExpr), TrExpr(e.Index), e.Index.Type);
          Boogie.Expr val = BoxIfNecessary(GetToken(updateExpr), TrExpr(e.Value), e.Value.Type);
          return FunctionCall(GetToken(updateExpr), mt.Finite ? "Map#Build" : "IMap#Build", maptype, seq, index, val);
        } else if (seqType is MultiSetType) {
          Boogie.Expr index = BoxIfNecessary(GetToken(updateExpr), TrExpr(e.Index), e.Index.Type);
          Boogie.Expr val = TrExpr(e.Value);
          return BoogieGenerator.UpdateMultisetMultiplicity(GetToken(updateExpr), seq, index, val);
        } else {
          Contract.Assert(false);
          throw new Cce.UnreachableException();
        }
      }

      private Expr TranslateMultiSelectExpr(MultiSelectExpr selectExpr) {
        MultiSelectExpr e = selectExpr;
        Type elmtType = UserDefinedType.ArrayElementType(e.Array.Type); ;

        Boogie.Expr fieldName = GetArrayIndexFieldName(GetToken(selectExpr), e.Indices);
        Boogie.Expr x = BoogieGenerator.ReadHeap(GetToken(selectExpr), HeapExpr, TrExpr(e.Array), fieldName);
        if (!ModeledAsBoxType(elmtType)) {
          x = BoogieGenerator.UnboxValue(GetToken(selectExpr), x, elmtType);
        }
        return x;
      }

      private Expr TranslateApplyExpr(ApplyExpr applyExpr) {
        int arity = applyExpr.Args.Count;
        var tt = applyExpr.Function.Type.AsArrowType;
        Contract.Assert(tt != null);
        Contract.Assert(tt.Arity == arity);

        {
          // optimisation: if this could have just as well been a FunctionCallExpr, call it as such!
          var con = applyExpr.Function as ConcreteSyntaxExpression;
          var recv = con == null ? applyExpr.Function : con.Resolved;
          var mem = recv as MemberSelectExpr;
          var fn = mem == null ? null : mem.Member as Function;
          if (fn != null) {
            return TrExpr(new FunctionCallExpr(applyExpr.Origin, fn.NameNode, mem.Obj, applyExpr.Origin, applyExpr.CloseParen, applyExpr.Args) {
              Function = fn,
              Type = applyExpr.Type,
              TypeApplication_AtEnclosingClass = mem.TypeApplicationAtEnclosingClass,
              TypeApplication_JustFunction = mem.TypeApplicationJustMember
            });
          }
        }

        Expr TrArg(Expression arg) => BoogieGenerator.BoxIfNotNormallyBoxed(arg.Origin, TrExpr(arg), arg.Type);

        var applied = FunctionCall(GetToken(applyExpr), BoogieGenerator.Apply(arity), Predef.BoxType,
          Concat(Map(tt.TypeArgs, BoogieGenerator.TypeToTy),
            Cons(HeapExprForArrow(applyExpr.Function.Type), Cons(TrExpr(applyExpr.Function), applyExpr.Args.ConvertAll(arg => TrArg(arg))))));

        return BoogieGenerator.UnboxUnlessInherentlyBoxed(applied, tt.Result);
      }

      private Expr TranslateMemberSelectExpr(MemberSelectExpr selectExpr) {
        return selectExpr.MemberSelectCase(
          field => {
            var useSurrogateLocal = BoogieGenerator.inBodyInitContext && Expression.AsThis(selectExpr.Obj) != null && !field.IsInstanceIndependentConstant;
            var fType = BoogieGenerator.TrType(field.Type);
            if (useSurrogateLocal) {
              // The stand-in has the type of the field's declaration, which may be a type parameter of a parent trait.
              var tok = GetToken(selectExpr);
              return BoogieGenerator.CondApplyUnbox(tok, new Boogie.IdentifierExpr(tok, BoogieGenerator.SurrogateName(field), fType),
                field.Type, selectExpr.Type);
            } else if (field is ConstantField) {
              var typeMap = selectExpr.TypeArgumentSubstitutionsWithParents();
              var args = GetTypeParams(field.EnclosingClass).ConvertAll(tp => BoogieGenerator.TypeToTy(typeMap[tp]));
              Boogie.Expr result;
              if (field.IsStatic) {
                result = new Boogie.NAryExpr(GetToken(selectExpr), new Boogie.FunctionCall(BoogieGenerator.GetReadonlyField(field)), args);
              } else {
                Boogie.Expr obj = BoogieGenerator.BoxifyForTraitParent(selectExpr.Origin, TrExpr(selectExpr.Obj), selectExpr.Member, selectExpr.Obj.Type);
                args.Add(obj);
                result = new Boogie.NAryExpr(GetToken(selectExpr), new Boogie.FunctionCall(BoogieGenerator.GetReadonlyField(field)), args);
              }
              result = BoogieGenerator.CondApplyUnbox(GetToken(selectExpr), result, field.Type, selectExpr.Type);
              return result;
            } else {
              Boogie.Expr obj = TrExpr(selectExpr.Obj);
              Boogie.Expr result;
              if (field.IsMutable) {
                var tok = GetToken(selectExpr);
                result = BoogieGenerator.ReadHeap(tok, HeapExpr, obj, new Boogie.IdentifierExpr(GetToken(selectExpr), BoogieGenerator.GetField(field)));
                result = BoogieGenerator.UnboxUnlessBoxType(tok, result, field.Type);
                return BoogieGenerator.CondApplyUnbox(tok, result, field.Type, selectExpr.Type);
              } else {
                result = new Boogie.NAryExpr(GetToken(selectExpr), new Boogie.FunctionCall(BoogieGenerator.GetReadonlyField(field)),
                  new List<Boogie.Expr> { obj });
                result = BoogieGenerator.CondApplyUnbox(GetToken(selectExpr), result, field.Type, selectExpr.Type);
                if (BoogieGenerator.IsLit(obj)) {
                  result = MaybeLit(result, BoogieGenerator.TrType(selectExpr.Type));
                }
                return result;
              }
            }
          },
          fn => {
            var typeMap = selectExpr.TypeArgumentSubstitutionsWithParents();
            var args = GetTypeParams(fn).ConvertAll(tp => BoogieGenerator.TypeToTy(typeMap[tp]));
            if (fn.IsFuelAware()) {
              args.Add(this.layerInterCluster.GetFunctionFuel(fn));
            }
            if (fn.IsOpaque || fn.IsMadeImplicitlyOpaque(options)) {
              args.Add(BoogieGenerator.GetRevealConstant(fn));
            }
            if (fn is TwoStateFunction) {
              args.Add(Old.HeapExpr);
            }
            if (!fn.IsStatic) {
              Boogie.Expr obj = BoogieGenerator.BoxifyForTraitParent(selectExpr.Origin, TrExpr(selectExpr.Obj), selectExpr.Member, selectExpr.Obj.Type);
              args.Add(obj);
            }
            return FunctionCall(GetToken(selectExpr), BoogieGenerator.FunctionHandle(fn), Predef.HandleType, args);
          });
      }

      private Expr TranslateMapDisplayExpr(MapDisplayExpr displayExpr) {
        Boogie.Type maptype = displayExpr.Finite ? Predef.MapType : Predef.IMapType;
        Boogie.Expr s = BoogieGenerator.FunctionCall(GetToken(displayExpr), displayExpr.Finite ? BuiltinFunction.MapEmpty : BuiltinFunction.IMapEmpty, Predef.BoxType);
        var isLit = true;
        foreach (MapDisplayEntry p in displayExpr.Elements) {
          var rawA = TrExpr(p.A);
          var rawB = TrExpr(p.B);
          isLit = isLit && BoogieGenerator.IsLit(rawA) && BoogieGenerator.IsLit(rawB);
          Boogie.Expr elt = BoxIfNecessary(GetToken(displayExpr), rawA, Cce.NonNull(p.A.Type));
          Boogie.Expr elt2 = BoxIfNecessary(GetToken(displayExpr), rawB, Cce.NonNull(p.B.Type));
          s = FunctionCall(GetToken(displayExpr), displayExpr.Finite ? "Map#Build" : "IMap#Build", maptype, s, elt, elt2);
        }
        if (isLit) {
          // Lit-lifting: All keys and values are lit, so the map is Lit too
          s = MaybeLit(s, Predef.BoxType);
        }
        return s;
      }

      private Expr TranslateBoogieFunctionCall(BoogieFunctionCall call) {
        var id = new Boogie.IdentifierExpr(GetToken(call), call.FunctionName, BoogieGenerator.TrType(call.DeclaredResultType));
        var args = new List<Boogie.Expr>();
        foreach (var arg in call.TyArgs) {
          args.Add(BoogieGenerator.TypeToTy(arg));
        }
        if (call.UsesHeap) {
          args.Add(HeapExpr);
        }
        if (call.UsesOldHeap) {
          args.Add(Old.HeapExpr);
        }
        foreach (var heapAtLabel in call.HeapAtLabels) {
          var bv = BplBoundVar("$Heap_at_" + heapAtLabel.AssignUniqueId(BoogieGenerator.CurrentIdGenerator), BoogieGenerator.Predef.HeapType, out var ve);
          args.Add(ve);
        }
        for (var i = 0; i < call.Args.Count; i++) {
          var arg = call.Args[i];
          args.Add(BoogieGenerator.ConvertRepresentation(GetToken(arg), TrExpr(arg), arg.Type, call.DeclaredArgTypes[i]));
        }
        var result = new Boogie.NAryExpr(GetToken(call), new Boogie.FunctionCall(id), args);
        return BoogieGenerator.ConvertRepresentation(GetToken(call), result, call.DeclaredResultType, call.Type);
      }

      private Expr TranslateSetDisplayExpr(SetDisplayExpr displayExpr) {
        Boogie.Expr s = BoogieGenerator.FunctionCall(GetToken(displayExpr), displayExpr.Finite ? BuiltinFunction.SetEmpty : BuiltinFunction.ISetEmpty, Predef.BoxType);
        var isLit = true;
        foreach (Expression ee in displayExpr.Elements) {
          var rawElement = TrExpr(ee);
          isLit = isLit && BoogieGenerator.IsLit(rawElement);
          Boogie.Expr ss = BoxIfNecessary(GetToken(displayExpr), rawElement, Cce.NonNull(ee.Type));
          s = BoogieGenerator.FunctionCall(GetToken(displayExpr), displayExpr.Finite ? BuiltinFunction.SetUnionOne : BuiltinFunction.ISetUnionOne, Predef.BoxType, s, ss);
        }
        if (isLit) {
          // Lit-lifting: All elements are lit, so the set is Lit too
          s = MaybeLit(s, Predef.BoxType);
        }
        return s;
      }


      public Expr TrExprSpecialFunctionCall(FunctionCallExpr expr) {
        Contract.Requires(expr.Function is SpecialFunction);
        string name = expr.Function.Name;
        if (BoundedCallables.IsCertify(expr.Function)) {
          return BoogieGenerator.TrBoundedCertify(GetToken(expr),
            TrExpr(expr.Args[0]), expr.Args[0].Type, TrExpr(expr.Args[1]), expr.Args[1].Type);
        } else if (name == "RotateLeft") {
          var w = expr.Type.AsBitVectorType.Width;
          Expression arg = expr.Args[0];
          return TrToFunctionCall(GetToken(expr), "LeftRotate_bv" + w, BoogieGenerator.BplBvType(w), TrExpr(expr.Receiver), BoogieGenerator.ConvertExpression(GetToken(expr), TrExpr(arg), arg.Type, expr.Type), false);
        } else if (name == "RotateRight") {
          var w = expr.Type.AsBitVectorType.Width;
          Expression arg = expr.Args[0];
          return TrToFunctionCall(GetToken(expr), "RightRotate_bv" + w, BoogieGenerator.BplBvType(w), TrExpr(expr.Receiver), BoogieGenerator.ConvertExpression(GetToken(expr), TrExpr(arg), arg.Type, expr.Type), false);
        } else {
          bool argsAreLitDummy;
          var args = FunctionInvocationArguments(expr, null, null, true, out argsAreLitDummy);
          var id = new Boogie.IdentifierExpr(GetToken(expr), expr.Function.FullSanitizedName, BoogieGenerator.TrType(expr.Type));
          return new Boogie.NAryExpr(GetToken(expr), new Boogie.FunctionCall(id), args);
        }
      }
      public Expr TrToFunctionCall(Boogie.IToken tok, string function, Boogie.Type returnType, Boogie.Expr e0, Boogie.Expr e1, bool liftLit) {
        Boogie.Expr re = FunctionCall(tok, function, returnType, e0, e1);
        if (liftLit) {
          re = MaybeLit(re, returnType);
        }
        return re;
      }

      private sealed record LambdaEnvironment(List<Variable> Binders, List<Variable> LayerBinders,
        Expr Heap, Expr Layer, ExpressionTranslator Translator,
        Dictionary<IVariable, Expression> Substitution, Substituter Substituter, Expr ArgumentTypes,
        Expr ArgumentAllocation);

      // Value and common facts use the same heap, boxed arguments, previous heap,
      // and explicit layer. Fresh copies are alpha-equivalent, including captures.
      private LambdaEnvironment BuildLambdaEnvironment(LambdaExpr e) {
        var binders = new List<Variable>();
        var generator = BoogieGenerator.CurrentIdGenerator.NestedFreshIdGenerator("$l#");
        // A lambda expression in "old" is applied in a later state, whose heap is still not the one of the
        // evaluation.  As in CheckWellformed, the name of the heap says so.
        var heap = BplBoundVar((RestrictsOldDomains ? "$Heap_at_" : "") + generator.FreshId("#heap#"), Predef.HeapType, binders);
        var arguments = e.BoundVars.Select(bv =>
          BplBoundVar(generator.FreshId($"#{bv.Name}#"), Predef.BoxType, binders)).ToList();
        var substitution = e.BoundVars.Zip(arguments, (bv, argument) =>
          new KeyValuePair<IVariable, Expression>(bv,
            new BoogieWrapper(BoogieGenerator.UnboxUnlessInherentlyBoxed(argument, bv.Type), bv.Type)))
          .ToDictionary(pair => pair.Key, pair => pair.Value);
        // The self-call allowance holds inside lambdas too: proving a lambda's precondition would otherwise
        // assume the CanCalls that it leaves out. The function's axioms, which hold only under those CanCalls,
        // need no allowance.
        var translator = new ExpressionTranslator(this, heap);
        if (HeapExpr != null) {
          translator = translator.WithOld(Old);
        }
        var layerBinders = new List<Variable>();
        var layer = BplBoundVar(generator.FreshId("#ly#"), Predef.LayerType, layerBinders);
        translator = translator.WithLayer(layer);
        var types = BplAnd(arguments.Zip(e.BoundVars,
          (argument, bv) => BoogieGenerator.MkIsBox(argument, bv.Type)));
        var allocated = BplAnd(arguments.Zip(e.BoundVars,
          (argument, bv) => BoogieGenerator.MkIsAllocBox(argument, bv.Type, heap)));
        return new LambdaEnvironment(binders, layerBinders, heap, layer, translator,
          substitution, new Substituter(null, substitution, new Dictionary<TypeParameter, Type>()), types, allocated);
      }

      private FiniteSetView BuildBoxedReadsFootprint(LambdaExpr e, List<FrameExpression> reads) {
        var tok = GetToken(e);
        var bvar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$reads#"), Predef.BoxType));
        var box = new Boogie.IdentifierExpr(tok, bvar);
        var reference = BoogieGenerator.FunctionCall(tok, BuiltinFunction.Unbox, Predef.RefType, box);
        var body = BplAnd(BoogieGenerator.MkIsBox(box, BoogieGenerator.program.SystemModuleManager.ObjectQ()),
          BoogieGenerator.InRWClause_Aux(tok, reference, box, null, reads, false, this, null, null,
            materializeFiniteSets: true, useSequenceContains: BoogieGenerator.LambdaFactsInArbitraryHeap(e)));
        return FiniteView(tok, new Boogie.LambdaExpr(tok, [], [bvar], null, body));
      }

      public Expr FiniteReadsSupport(IEnumerable<FrameExpression> reads, bool anyGoodHeap = false) {
        Expr support = Boogie.Expr.True;
        foreach (var frame in reads) {
          if (frame.E is not WildcardExpr && frame.E is not SetDisplayExpr &&
              frame.E.Type.NormalizeToAncestorType() is SetType { Finite: false }) {
            // An infinite reference iset has a finite footprint only when all
            // selected references belong to a good heap's finite allocation universe.
            // The ordinary rule uses this good heap. The all-heaps rule (issue 703) may
            // be in a heap that is not good, so it asks for the iset value at hand to be
            // allocated in some good heap instead.
            var value = TrExpr(frame.E);
            support = BplAnd(support, anyGoodHeap
              ? AllocatedInSomeGoodHeap(GetToken(frame.E), heap => BoogieGenerator.MkIsAlloc(value, frame.E.Type, heap))
              : BoogieGenerator.MkIsAlloc(value, frame.E.Type, HeapExpr));
          }
        }
        return support;
      }

      private Boogie.LambdaExpr BuildLambdaHandleFamily(LambdaExpr e, LambdaEnvironment environment) {
        var et = environment.Translator;
        var body = et.TrExpr(BoogieGenerator.Substitute(e.Body, null, environment.Substitution));
        body = BoogieGenerator.BoxIfNotNormallyBoxed(body.tok, body, e.Body.Type);
        Expr requires = environment.ArgumentTypes;
        if (e.Range != null) {
          var range = BoogieGenerator.Substitute(e.Range, null, environment.Substitution);
          requires = BplAnd(requires, BplImp(et.CanCallAssumption(range), et.TrExpr(range)));
        }
        var reads = e.Reads.Expressions.ConvertAll(environment.Substituter.SubstFrameExpr);
        Boogie.LambdaExpr MapOf(Expr value) => new(GetToken(e), [], environment.Binders, null, value);
        var readsMap = BoogieGenerator.LeavesReadsSetOpen(reads)
          ? BoogieGenerator.OpenReadsMap(GetToken(e), e.BoundVars.Count, MapOf(body), MapOf(requires))
          : MapOf(et.BuildBoxedReadsFootprint(e, reads).SetValue);
        return new Boogie.LambdaExpr(GetToken(e), [], environment.LayerBinders, null,
          BoogieGenerator.FunctionDomainTags
            // With domain tags (issue 374), the handle records its parameters' declared types.
            // A lambda over int, real, bool and ORDINAL only uses BasicHandleN, whose selectors
            // are unguarded.
            ? FunctionCall(GetToken(e),
              e.BoundVars.All(bv => BoogieGenerator.IsBasicDomainType(bv.Type))
                ? BoogieGenerator.BasicHandle(e.BoundVars.Count)
                : BoogieGenerator.TagHandle(e.BoundVars.Count), Predef.HandleType,
              e.BoundVars.Select(bv => BoogieGenerator.TypeToTy(bv.Type)).Concat(new List<Expr> {
                MapOf(body),
                MapOf(requires),
                readsMap
              }).ToList())
            : FunctionCall(GetToken(e), BoogieGenerator.Handle(e.BoundVars.Count), Predef.BoxType,
              MapOf(body),
              MapOf(requires),
              readsMap));
      }

      private Expr TrLambdaExpr(LambdaExpr e) {
        var family = BuildLambdaHandleFamily(e, BuildLambdaEnvironment(e));
        return MaybeLit(
          BoogieGenerator.FunctionCall(GetToken(e), BuiltinFunction.AtLayer, Predef.HandleType, family,
            layerIntraCluster != null ? layerIntraCluster.ToExpr() : layerInterCluster.ToExpr()),
          Predef.HandleType);
      }

      private sealed class TotalDatatypeDestructorCollector : BottomUpVisitor {
        public bool Found { get; private set; }

        protected override void VisitOneExpr(Expression expr) {
          if (expr is MemberSelectExpr { Member: DatatypeDestructor dtor } &&
              dtor.EnclosingCtors.Count == dtor.EnclosingCtors[0].EnclosingDatatype.Ctors.Count) {
            Found = true;
          }
        }
      }

      private Expr LambdaRangeCaptureGuard(LambdaExpr e, Expr heap, bool arbitraryHeap = false) {
        bool usesHeap = false, usesOldHeap = false;
        var heapAt = new HashSet<Label>();
        Type usesThis = null;
        var freeVariables = new HashSet<IVariable>();
        FreeVariablesUtil.ComputeFreeVariables(BoogieGenerator.options, e, freeVariables,
          ref usesHeap, ref usesOldHeap, heapAt, ref usesThis, true);
        usesOldHeap |= UsesPreviousHeap(e);
        var capturedHeaps = new List<Expr>();
        if (usesOldHeap) {
          capturedHeaps.Add(Old.HeapExpr);
        }
        foreach (var label in heapAt.OrderBy(label => label.Name, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          capturedHeaps.Add(OldAt(label).HeapExpr);
        }
        Expr guard = Expr.True;
        foreach (var capturedHeap in capturedHeaps) {
          if (capturedHeap == null) {
            return Expr.False;
          }
          guard = BplAnd(guard, BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, capturedHeap));
          guard = BplAnd(guard, BoogieGenerator.HeapSameOrSucc(capturedHeap, heap));
        }
        foreach (var variable in freeVariables.OrderBy(variable => variable.UniqueName, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          if (variable.Type.MayShowReferences) {
            var value = BoogieGenerator.TrVar(e.Origin, variable);
            guard = BplAnd(guard, BoogieGenerator.MkIs(value, variable.Type));
            if (!arbitraryHeap) {
              guard = BplAnd(guard, BoogieGenerator.MkIsAlloc(value, variable.Type, heap));
            }
          }
        }
        if (usesThis != null) {
          var receiver = new Boogie.IdentifierExpr(e.Origin, This, BoogieGenerator.TrType(usesThis));
          guard = BplAnd(guard, BoogieGenerator.MkIs(receiver, usesThis));
          if (!arbitraryHeap) {
            guard = BplAnd(guard, BoogieGenerator.MkIsAlloc(receiver, usesThis, heap));
          }
        }
        return guard;
      }

      private Expr LambdaCanCallAssumption(LambdaExpr e, CanCallOptions cco) {
        var environment = BuildLambdaEnvironment(e);
        var et = environment.Translator;
        // These source-scoped facts now retain formal allocation premises. Make
        // existing arrow result-allocation consequences available at the actual
        // applications used in this lambda, including pure applications at OneHeap.
        var lambdaOptions = (cco ?? new CanCallOptions(false, null)).WithArrowAllocationFacts();
        var arbitraryHeap = BoogieGenerator.LambdaFactsInArbitraryHeap(e);
        var reads = e.Reads.Expressions.ConvertAll(environment.Substituter.SubstFrameExpr);
        var bodyFacts = et.CanCallAssumption(Substitute(e.Body, null, environment.Substitution), lambdaOptions);
        Expr readsFacts = Boogie.Expr.True;
        foreach (var frame in reads) {
          readsFacts = BplAnd(readsFacts, et.CanCallAssumption(frame.E, lambdaOptions));
        }
        var footprintFact = BoogieGenerator.LeavesReadsSetOpen(reads)
          ? Boogie.Expr.True
          : et.DefineFiniteSetView(GetToken(e), et.BuildBoxedReadsFootprint(e, reads));
        if (reads.Count != 0) {
          readsFacts = BplAnd(readsFacts, BplImp(et.FiniteReadsSupport(reads, arbitraryHeap), footprintFact));
        }
        var range = e.Range == null ? null : Substitute(e.Range, null, environment.Substitution);
        var rangeFacts = range == null ? Boogie.Expr.True : et.CanCallAssumption(range, lambdaOptions);
        var recoverRange = range != null && options.Get(CommonOptionBag.AdditionalAxioms);
        if (!recoverRange && reads.Count == 0 && bodyFacts is Boogie.LiteralExpr { IsTrue: true } &&
            rangeFacts is Boogie.LiteralExpr { IsTrue: true }) {
          // The only fact is the constant empty footprint, already independent
          // of the formals and range. A guarded selector quantifier is redundant.
          return footprintFact;
        }
        Expr facts = BplAnd(readsFacts, bodyFacts);
        Expr rangeValue = null;
        if (range != null) {
          rangeValue = et.TrExpr(range);
          // Reads are checked before the range. Full heap agreement compares
          // them even where the precondition is false.
          facts = arbitraryHeap
            ? BplAnd(readsFacts, BplAnd(rangeFacts, BplImp(rangeValue, bodyFacts)))
            : BplAnd(rangeFacts, BplImp(rangeValue, facts));
        }
        // Lambda source well-formedness checks its formals with ISALLOC in this
        // future heap. Export child permissions only under those same premises.
        // With --heap-free-lambda-facts, a lambda that LambdaFactsInEveryHeap selects is
        // checked in an arbitrary good heap without its formals' allocation
        // (CheckWellformed), so its permissions are exported under exactly those
        // premises: the formals' types and a good heap.  Its selector patterns then
        // also take their type arguments as bound variables, so that they match an
        // application of this family at any arrow type, such as a subset check at
        // A -> nat of a lambda typed A -> int.
        // The bounded all-heaps check also omits goodness. Its allowed calls
        // cannot import nontrivial argument allocation, and its scalar field
        // reads do not rely on a good heap for source membership.
        var everyHeap = arbitraryHeap || BoogieGenerator.LambdaFactsInEveryHeap(e);
        var guard = arbitraryHeap ? environment.ArgumentTypes : everyHeap
          ? BplAnd(environment.ArgumentTypes,
              BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, environment.Heap))
          : BplAnd(BplAnd(environment.ArgumentTypes, environment.ArgumentAllocation),
              BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, environment.Heap));
        if (!everyHeap && HeapExpr != null && HeapExpr is not Boogie.IdentifierExpr { Name: "$OneHeap" }) {
          guard = BplAnd(guard, BoogieGenerator.HeapSameOrSucc(HeapExpr, environment.Heap));
        }
        // Heap-independent definitions use $OneHeap as a translation placeholder,
        // not an actual source formation heap. Their well-formedness proof is
        // generic in a good heap, which can be this allocated formal-argument heap.
        // Actual current, previous, and labeled heaps retain their succession guard.
        var tok = GetToken(e);
        var familyVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
          BoogieGenerator.CurrentIdGenerator.FreshId("$lambdaFamily#"),
          new Boogie.MapType(tok, [], [Predef.LayerType], Predef.HandleType)));
        var family = new Boogie.IdentifierExpr(tok, familyVar);
        var handle = BoogieGenerator.FunctionCall(tok, BuiltinFunction.AtLayer, Predef.HandleType,
          family, environment.Layer);
        var arguments = environment.Binders.Skip(1).Select(variable =>
          (Expr)new Boogie.IdentifierExpr(tok, variable)).ToList();
        var typeBinders = new List<Variable>();
        var selectorTypes = everyHeap
          ? e.Type.AsArrowType.TypeArgs.Select(_ => {
            var typeVar = new Boogie.BoundVariable(tok, new Boogie.TypedIdent(tok,
              BoogieGenerator.CurrentIdGenerator.FreshId("$lambdaTy#"), Predef.Ty));
            typeBinders.Add(typeVar);
            return (Expr)new Boogie.IdentifierExpr(tok, typeVar);
          }).ToList()
          : Map(e.Type.AsArrowType.TypeArgs, BoogieGenerator.TypeToTy);
        var selectorArguments = Concat(selectorTypes, Cons(environment.Heap, Cons(handle, arguments)));
        // Selector patterns cover the family, layer, heap, and arguments. An
        // equality-guarded family alias prevents interpreted captures from being
        // expanded into patterns; it names only this exact source lambda family.
        var readsSelector = FunctionCall(tok, BoogieGenerator.Reads(e.BoundVars.Count), Predef.SetType, selectorArguments);
        var requiresSelector = FunctionCall(tok, BoogieGenerator.Requires(e.BoundVars.Count), Boogie.Type.Bool, selectorArguments);
        var applySelector = FunctionCall(tok, BoogieGenerator.Apply(e.BoundVars.Count), Predef.BoxType, selectorArguments);
        var trigger = new Boogie.Trigger(tok, true, [readsSelector],
          new Boogie.Trigger(tok, true, [requiresSelector],
            new Boogie.Trigger(tok, true, [applySelector])));
        if (reads.Count == 0) {
          var goodHeap = BoogieGenerator.FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, environment.Heap);
          if (!everyHeap) {
            // Pure arrow applications use $OneHeap. Match that application with a
            // good future heap while retaining the formal allocation and heap-
            // succession premises in the body of this same quantifier.  (With every
            // heap, the selector patterns bind the heap, which can be $OneHeap.)
            var pureSelectorArguments = Concat(Map(e.Type.AsArrowType.TypeArgs, BoogieGenerator.TypeToTy),
              Cons(BoogieGenerator.NewOneHeapExpr(tok), Cons(handle, arguments)));
            var pureApplySelector = FunctionCall(tok, BoogieGenerator.Apply(e.BoundVars.Count), Predef.BoxType,
              pureSelectorArguments);
            trigger = new Boogie.Trigger(tok, true, [pureApplySelector, goodHeap], trigger);
          }
          var constructorFacts = new TotalDatatypeDestructorCollector();
          constructorFacts.Visit(e.Body);
          if (e.Range != null) {
            constructorFacts.Visit(e.Range);
          }
          if (constructorFacts.Found && !everyHeap) {
            // Match this pattern only when the source's existing child facts
            // contain a total datatype destructor's constructor fact. Pure arrow
            // subtype checks can need that fact before any result application;
            // their selector types can also differ from the source result type.
            // The complete native guard and exact family equality are unchanged.
            // (With every heap, these terms cannot mention the bound type arguments,
            // which every pattern must; the type-general selector patterns match the
            // application that such a subtype check makes.)
            var sourceTriggerTerms = new List<Expr> { handle, goodHeap };
            sourceTriggerTerms.AddRange(arguments.Zip(e.BoundVars,
              (argument, bv) => BoogieGenerator.MkIsBox(argument, bv.Type)));
            trigger = new Boogie.Trigger(tok, true, sourceTriggerTerms, trigger);
          }
        }
        var actualFamily = BuildLambdaHandleFamily(e, BuildLambdaEnvironment(e));
        var familyGuard = BplAnd(Boogie.Expr.Eq(family, actualFamily), guard);
        // With --heap-free-lambda-facts, typeBinders bind the selectors' type
        // arguments; every quantifier over these selectors binds them too.
        var binders = Cons<Variable>(familyVar,
          environment.LayerBinders.Concat(environment.Binders).Concat(typeBinders).ToList());
        var guardedFacts = BplForall(binders, trigger, BplImp(familyGuard, facts));
        if (recoverRange) {
          // The native Handle selector exports only the sufficient direction.
          // For this source lambda family value, its range is also necessary.
          // Match this consequence only at an existing requires selection;
          // reads and apply selections still expose only the original facts.
          var captures = LambdaRangeCaptureGuard(e, environment.Heap, arbitraryHeap);
          // Under FormalTypes, Range implies the stored map
          // FormalTypes && (CanCall(range) ==> Range). Its native selector
          // already supplies the sufficient direction of this equality.
          var rangeEquality = Boogie.Expr.Iff(requiresSelector, rangeValue);
          var requiresTrigger = new Boogie.Trigger(tok, true, [requiresSelector]);
          guardedFacts = BplAnd(guardedFacts,
            BplForall(binders, requiresTrigger, BplImp(BplAnd(familyGuard, captures), rangeEquality)));
        }
        // With no reads expressions the characteristic predicate is constant
        // false, independent of the lambda's arguments, heap, and precondition.
        // Its exact empty finite view therefore needs no formal-domain premise.
        // Emit this closed fact once: D && (forall x :: G ==> D && F) is equivalent
        // to D && (forall x :: G ==> F). The caller preserves enclosing source guards.
        return reads.Count == 0 ? BplAnd(footprintFact, guardedFacts) : guardedFacts;
      }

      private Expr ArrowApplicationAllocationFact(ApplyExpr e) {
        var arrow = e.Function.Type.AsArrowType;
        var heap = HeapExprForArrow(e.Function.Type);
        var function = TrExpr(e.Function);
        var types = Map(arrow.TypeArgs, BoogieGenerator.TypeToTy);
        var arguments = e.Args.ConvertAll(argument =>
          BoogieGenerator.BoxIfNotNormallyBoxed(argument.Origin, TrExpr(argument), argument.Type));
        var selectorArguments = Concat(types, Cons(heap, Cons(function, arguments)));
        var allocated = BoogieGenerator.MkIsAlloc(function, BoogieGenerator.ClassTyCon(arrow, types), heap);
        for (var i = 0; i < arguments.Count; i++) {
          allocated = BplAnd(allocated, BoogieGenerator.MkIsAllocBox(arguments[i], arrow.Args[i], heap));
        }
        var requires = FunctionCall(e.Origin, Requires(e.Args.Count), Boogie.Type.Bool, selectorArguments);
        var goodHeap = BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, heap);
        var applied = FunctionCall(e.Origin, Apply(e.Args.Count), Predef.BoxType, selectorArguments);
        var resultAllocated = BoogieGenerator.MkIsAllocBox(applied, arrow.Result, heap);
        // This is an instance of the existing allocated-arrow result axiom in
        // Types.cs. Every premise and the exact selector heap remain explicit;
        // it does not connect OneHeap to a current or previous heap.
        return BplImp(BplAnd(BplAnd(goodHeap, allocated), requires), resultAllocated);
      }

      // A source-scoped consequence of pure application semantics, rather than
      // an instance of the native Apply axiom: the native theory does not connect
      // Apply at OneHeap with Apply at an unrelated good heap. Retain the
      // actual-heap, type, allocation, precondition and capture guards.
      private Expr PureArrowApplicationAllocationFact(ApplyExpr e) {
        if (!e.Function.Type.IsArrowTypeWithoutReadEffects || HeapExpr == null ||
            HeapExpr is Boogie.IdentifierExpr { Name: "$OneHeap" }) {
          return Expr.True;
        }
        var heap = HeapExpr;
        var arrow = e.Function.Type.AsArrowType;
        var function = TrExpr(e.Function);
        var types = Map(arrow.TypeArgs, BoogieGenerator.TypeToTy);
        var arguments = e.Args.ConvertAll(argument =>
          BoogieGenerator.BoxIfNotNormallyBoxed(argument.Origin, TrExpr(argument), argument.Type));
        var selectorArguments = Concat(types,
          Cons(BoogieGenerator.NewOneHeapExpr(e.Origin), Cons(function, arguments)));
        Expr guard = BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, heap);
        guard = BplAnd(guard, BoogieGenerator.MkIs(function, BoogieGenerator.ClassTyCon(arrow, types)));
        guard = BplAnd(guard, BoogieGenerator.MkIsAlloc(function, BoogieGenerator.ClassTyCon(arrow, types), heap));
        for (var i = 0; i < arguments.Count; i++) {
          guard = BplAnd(guard, BoogieGenerator.MkIs(arguments[i], types[i], true));
          guard = BplAnd(guard, BoogieGenerator.MkIsAllocBox(arguments[i], arrow.Args[i], heap));
        }
        guard = BplAnd(guard, FunctionCall(e.Origin, Requires(e.Args.Count), Boogie.Type.Bool, selectorArguments));
        var reads = FunctionCall(e.Origin, Reads(e.Args.Count), Predef.SetType, selectorArguments);
        var empty = BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.SetEmpty, Predef.BoxType);
        guard = BplAnd(guard, BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.SetEqual, null, reads, empty));

        // Retain actual captures as well as the allocated function and arguments.
        // This also keeps a captured previous/labeled heap at or before this heap.
        bool usesHeap = false, usesOldHeap = false;
        var heapAt = new HashSet<Label>();
        Type usesThis = null;
        var fvs = new HashSet<IVariable>();
        FreeVariablesUtil.ComputeFreeVariables(BoogieGenerator.options, e, fvs,
          ref usesHeap, ref usesOldHeap, heapAt, ref usesThis, true);
        usesOldHeap |= UsesPreviousHeap(e);
        var capturedHeaps = new List<Expr>();
        if (usesOldHeap) {
          capturedHeaps.Add(Old.HeapExpr);
        }
        foreach (var label in heapAt.OrderBy(label => label.Name, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          capturedHeaps.Add(OldAt(label).HeapExpr);
        }
        foreach (var capturedHeap in capturedHeaps) {
          if (capturedHeap == null) {
            return Expr.True;
          }
          guard = BplAnd(guard, BoogieGenerator.HeapSameOrSucc(capturedHeap, heap));
        }
        foreach (var v in fvs.OrderBy(v => v.UniqueName, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          if (v.Type.MayShowReferences) {
            guard = BplAnd(guard, BoogieGenerator.MkIsAlloc(BoogieGenerator.TrVar(e.Origin, v), v.Type, heap));
          }
        }
        if (usesThis != null) {
          guard = BplAnd(guard, BoogieGenerator.MkIsAlloc(
            new Boogie.IdentifierExpr(e.Origin, This, BoogieGenerator.TrType(usesThis)), usesThis, heap));
        }
        var applied = FunctionCall(e.Origin, Apply(e.Args.Count), Predef.BoxType, selectorArguments);
        var resultAllocated = BoogieGenerator.MkIsAllocBox(applied, arrow.Result, heap);
        return BplImp(guard, resultAllocated);
      }

      /// <summary>
      /// A lambda value is allocated in any good heap in which what it captures is allocated: its free variables, and
      /// "this" if it uses it.  A lambda that uses the previous heap ("old", "fresh", "unchanged", a two-state function
      /// or lemma) or the heap at a label also captures that heap, which the heap must be or succeed.  The arrow
      /// allocation axiom is an implication, from an allocated function value to its reads set and results
      /// (erniecohen/dafny#132), so this is how a lambda is known to be allocated.
      /// </summary>
      private Expr LambdaAllocation(LambdaExpr e) {
        bool usesHeap = false, usesOldHeap = false;
        var heapAt = new HashSet<Label>();
        Type usesThis = null;
        var fvs = new HashSet<IVariable>();
        FreeVariablesUtil.ComputeFreeVariables(BoogieGenerator.options, e, fvs, ref usesHeap, ref usesOldHeap, heapAt, ref usesThis, true);
        usesOldHeap |= UsesPreviousHeap(e);
        var varNameGen = BoogieGenerator.CurrentIdGenerator.NestedFreshIdGenerator("$la#");
        var hVar = BplBoundVar(varNameGen.FreshId("#heap#"), Predef.HeapType, out var h);
        Bpl.Expr captured = BoogieGenerator.FunctionCall(e.Origin, BuiltinFunction.IsGoodHeap, null, h);
        var capturedHeaps = new List<Bpl.Expr>();
        if (usesOldHeap) {
          capturedHeaps.Add(Old.HeapExpr);
        }
        foreach (var label in heapAt.OrderBy(l => l.Name, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          capturedHeaps.Add(OldAt(label).HeapExpr);
        }
        foreach (var heap in capturedHeaps) {
          if (heap == null) {
            return Expr.True;
          }
          captured = BplAnd(captured, BplOr(Bpl.Expr.Eq(heap, h), BoogieGenerator.HeapSucc(heap, h)));
        }
        foreach (var v in fvs.OrderBy(v => v.UniqueName, ModuleNamingScope.Current != null ? StringComparer.Ordinal : StringComparer.CurrentCulture)) {
          if (v.Type.MayShowReferences) {
            captured = BplAnd(captured, BoogieGenerator.MkIsAlloc(BoogieGenerator.TrVar(e.Origin, v), v.Type, h));
          }
        }
        if (usesThis != null) {
          captured = BplAnd(captured, BoogieGenerator.MkIsAlloc(new Bpl.IdentifierExpr(e.Origin, This, BoogieGenerator.TrType(usesThis)), usesThis, h));
        }
        // A trigger cannot hold the lambda, which binds variables, so a let names its value.
        var fVar = BplBoundVar(varNameGen.FreshId("#f#"), Predef.HandleType, out var f);
        var allocated = BoogieGenerator.MkIsAlloc(f, e.Type.AsArrowType, h);
        var rule = new Bpl.ForallExpr(e.Origin, [hVar], BplTrigger(allocated), BplImp(captured, allocated));
        return new Bpl.LetExpr(e.Origin, [fVar], [TrExpr(e)], null, rule);
      }

      /// <summary>
      /// Whether the expression uses the previous heap in a way that ComputeFreeVariables does not report:
      /// a two-state function without a label, called or as a value, or a call of a two-state lemma without
      /// a label in a statement of the expression.  None of these occurs in a one-state context, whose
      /// translation has no previous heap.
      /// </summary>
      private static bool UsesPreviousHeap(Expression e) {
        return e is FunctionCallExpr { Function: TwoStateFunction, AtLabel: null }
          || e is MemberSelectExpr { Member: TwoStateFunction or TwoStateLemma, AtLabel: null }
          || (e is StmtExpr s && s.S.SubExpressionsIncludingTransitiveSubStatements.Any(UsesPreviousHeap))
          || e.SubExpressions.Any(UsesPreviousHeap);
      }

      public Expression DesugarMatchExpr(MatchExpr e) {
        Contract.Requires(e != null);
        // Translate:
        //   match S
        //   case C(i, j) => X
        //   case D(k, l) => Y
        //   case E(m, n) => Z
        // into:
        //   if S.C? then
        //     X[i,j := S.dC0, S.dC1]
        //   else if S.D? then
        //     Y[k,l := S.dD0, S.dD1]
        //   else
        //     Z[m,n := S.dE0, S.dE1]
        // As a special case, when there are no cases at all (which, in a correct program, means the
        // match expression is unreachable), the translation is:
        //   t
        // where is "t" is some value (in particular, the default value) of the expected type.
        Expression r = null;
        for (int i = e.Cases.Count; 0 <= --i;) {
          var mc = e.Cases[i];
          var substMap = new Dictionary<IVariable, Expression>();
          var argIndex = 0;
          foreach (var bv in mc.Arguments) {
            if (!LocalVariable.HasWildcardName(bv)) {
              var dtor = mc.Ctor.Destructors[argIndex];
              var dv = new MemberSelectExpr(bv.Origin, e.Source, dtor);
              substMap.Add(bv, dv);
            }
            argIndex++;
          }
          var c = BoogieGenerator.Substitute(mc.Body, null, substMap);
          if (r == null) {
            r = c;
          } else {
            var test = new MemberSelectExpr(mc.Origin, e.Source, mc.Ctor.QueryField);
            var ite = new ITEExpr(mc.Origin, false, test, c, r);
            ite.Type = e.Type;
            r = ite;
          }
        }
        return r ?? new BoogieWrapper(ArbitraryValue(e.Type), e.Type);
      }

      public Boogie.Expr TrBoundVariables(List<BoundVar/*!*/> boundVars, List<Variable> bvars) {
        return TrBoundVariables(boundVars, bvars, null);
      }

      /// <summary>
      /// If "locals" is given, the variables are translated as local variables and added to "locals". Those of a
      /// statement that has been translated before in the same implementation are shared with that translation.
      /// </summary>
      public Boogie.Expr TrBoundVariables(List<BoundVar/*!*/> boundVars, List<Variable> bvars, Variables/*?*/ locals, List<bool>/*?*/ freeOfAlloc = null) {
        Contract.Requires(boundVars != null);
        Contract.Requires(bvars != null);
        Contract.Requires(freeOfAlloc == null || freeOfAlloc.Count == boundVars.Count);
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);

        Boogie.Expr typeAntecedent = Boogie.Expr.True;
        var i = 0;
        foreach (BoundVar bv in boundVars) {
          var tid = new Boogie.TypedIdent(bv.Origin, bv.AssignUniqueName(BoogieGenerator.CurrentDeclaration.IdGenerator), BoogieGenerator.TrType(bv.Type));
          Boogie.Variable bvar;
          if (locals != null) {
            bvar = locals.GetOrAdd(new Boogie.LocalVariable(bv.Origin, tid));
          } else {
            bvar = new Boogie.BoundVariable(bv.Origin, tid);
          }
          bvars.Add(bvar);
          var useAlloc = freeOfAlloc == null || freeOfAlloc[i] ? NOALLOC : ISALLOC;
          Boogie.Expr wh = BoogieGenerator.GetWhereClause(bv.Origin, new Boogie.IdentifierExpr(bv.Origin, bvar), bv.Type, this, useAlloc);
          if (wh != null) {
            typeAntecedent = BplAnd(typeAntecedent, wh);
          }
          i++;
        }
        return typeAntecedent;
      }

      public List<Tuple<Boogie.Variable, Boogie.Expr>> TrBoundVariables_SeparateWhereClauses(List<BoundVar/*!*/> boundVars, bool allocated = false) {
        Contract.Requires(boundVars != null);
        Contract.Ensures(Contract.Result<List<Tuple<Boogie.Variable, Boogie.Expr>>>() != null);

        var varsAndAntecedents = new List<Tuple<Boogie.Variable, Boogie.Expr>>();
        foreach (BoundVar bv in boundVars) {
          var tid = new Boogie.TypedIdent(bv.Origin, bv.AssignUniqueName(BoogieGenerator.CurrentDeclaration.IdGenerator), BoogieGenerator.TrType(bv.Type));
          var bvar = new Boogie.BoundVariable(bv.Origin, tid);
          var wh = BoogieGenerator.GetWhereClause(bv.Origin, new Boogie.IdentifierExpr(bv.Origin, bvar), bv.Type, this,
            allocated && bv.Type.MayShowReferences ? ISALLOC : NOALLOC);
          varsAndAntecedents.Add(Tuple.Create<Boogie.Variable, Boogie.Expr>(bvar, wh));
        }
        return varsAndAntecedents;
      }

      public Boogie.Expr TrBoundVariablesRename(List<BoundVar> boundVars, List<Variable> bvars, out Dictionary<IVariable, Expression> substMap) {
        Contract.Requires(boundVars != null);
        Contract.Requires(bvars != null);

        substMap = new Dictionary<IVariable, Expression>();
        Boogie.Expr typeAntecedent = Boogie.Expr.True;
        foreach (BoundVar bv in boundVars) {
          var newBoundVar = new BoundVar(bv.Origin, bv.Name, bv.Type);
          IdentifierExpr ie = new IdentifierExpr(newBoundVar.Origin, newBoundVar.AssignUniqueName(BoogieGenerator.CurrentDeclaration.IdGenerator)) {
            Var = newBoundVar,
            Type = newBoundVar.Type
          };
          substMap.Add(bv, ie);
          Boogie.Variable bvar = new Boogie.BoundVariable(newBoundVar.Origin, new Boogie.TypedIdent(newBoundVar.Origin, newBoundVar.AssignUniqueName(BoogieGenerator.CurrentDeclaration.IdGenerator), BoogieGenerator.TrType(newBoundVar.Type)));
          bvars.Add(bvar);
          var bIe = new Boogie.IdentifierExpr(bvar.tok, bvar);
          Boogie.Expr wh = BoogieGenerator.GetWhereClause(bv.Origin, bIe, newBoundVar.Type, this, NOALLOC);
          if (wh != null) {
            typeAntecedent = BplAnd(typeAntecedent, wh);
          }
        }
        return typeAntecedent;
      }

      /// <summary>
      /// Whether translating "expr" needs a heap: whether it reads a mutable location, calls a function that
      /// reads the heap, applies an arrow with read effects, or refers to a previous or allocation state.
      /// The bodies of lambdas, which are translated in their own heap, are not considered.
      /// </summary>
      private static bool NeedsHeap(Expression expr) {
        switch (expr) {
          case null or LambdaExpr:
            return false;
          case OldExpr or UnchangedExpr or MultiSelectExpr:
            return true;
          case UnaryOpExpr { Op: UnaryOpExpr.Opcode.Fresh or UnaryOpExpr.Opcode.Allocated }:
            return true;
          case FunctionCallExpr call when call.Function == null || call.Function.ReadsHeap || call.Function is TwoStateFunction:
            return true;
          case MemberSelectExpr { Member: Field { IsMutable: true } or TwoStateFunction }:
            return true;
          case ApplyExpr apply when !apply.Function.Type.IsArrowTypeWithoutReadEffects:
            return true;
          case SeqSelectExpr select when select.Seq.Type.IsArrayType:
            return true;
          case SeqConstructionExpr construction when !construction.Initializer.Type.IsArrowTypeWithoutReadEffects:
            return true;
        }
        return expr.SubExpressions.Any(NeedsHeap);
      }

      public List<Boogie.Expr> FunctionInvocationArguments(FunctionCallExpr e, Boogie.Expr layerArgument, Boogie.Expr revealArgument) {
        bool dummy;
        return FunctionInvocationArguments(e, layerArgument, revealArgument, false, out dummy);
      }

      public List<Boogie.Expr> FunctionInvocationArguments(FunctionCallExpr e, Boogie.Expr layerArgument, Boogie.Expr revealArgument, bool omitHeapArgument, out bool argsAreLit) {
        Contract.Requires(e != null);
        Contract.Ensures(Contract.Result<List<Boogie.Expr>>() != null);

        var args = new List<Boogie.Expr>();

        // first add type arguments
        var tyParams = GetTypeParams(e.Function);
        var tySubst = e.TypeArgumentSubstitutionsWithParents();
        args.AddRange(BoogieGenerator.TrTypeArgs(tySubst, tyParams));

        if (layerArgument != null) {
          args.Add(layerArgument);
        }
        if (revealArgument != null) {
          args.Add(revealArgument);
        }
        if (e.Function is TwoStateFunction) {
          args.Add(OldAt(e.AtLabel).HeapExpr);
        }
        if (!omitHeapArgument && e.Function.ReadsHeap) {
          Contract.Assert(HeapExpr != null);
          args.Add(HeapExpr);
          // If the function doesn't use the heap, but global settings say to use it,
          // then we want to quantify over the heap so that heap in the trigger can match over
          // heap modifying operations. (see Test/dafny4/Bug144.dfy)
          bool usesHeap = e.Function.ReadsHeap || e.Function.Ins.Any(f => f.Type.IsRefType);
          if (!usesHeap) {
            Statistics_HeapAsQuantifierCount++;
          }
        }
        argsAreLit = true;
        if (!e.Function.IsStatic) {
          var tr_ee = BoogieGenerator.BoxifyForTraitParent(e.Origin, TrExpr(e.Receiver), e.Function, e.Receiver.Type);
          argsAreLit = argsAreLit && BoogieGenerator.IsLit(tr_ee);
          args.Add(tr_ee);
        }
        for (int i = 0; i < e.Args.Count; i++) {
          Expression ee = e.Args[i];
          Type t = e.Function.Ins[i].Type;
          Expr tr_ee = TrExpr(ee);
          argsAreLit = argsAreLit && BoogieGenerator.IsLit(tr_ee);
          args.Add(BoogieGenerator.AdaptBoxing(GetToken(e), tr_ee, Cce.NonNull(ee.Type), t));
        }
        return args;
      }

      public Boogie.Expr GetArrayIndexFieldName(IOrigin tok, List<Expression> indices) {
        return BoogieGenerator.GetArrayIndexFieldName(tok, indices.ConvertAll(idx => {
          var e = TrExpr(idx);
          return BoogieGenerator.ConvertExpression(GetToken(idx), e, idx.Type, Type.Int);
        }));
      }

      public Boogie.Expr BoxIfNecessary(IOrigin tok, Boogie.Expr e, Type fromType) {
        Contract.Requires(tok != null);
        Contract.Requires(e != null);
        Contract.Requires(fromType != null);
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);
        return BoogieGenerator.BoxIfNecessary(tok, e, fromType);
      }

      private static readonly Dictionary<string, string> NullaryAttributesToTranslate;

      private static readonly HashSet<string> NullaryAttributesToCopy = [
        .. new[] {
          "focus",
          "isolate",
          "ignore",
          "selective_checking",
          "split",
          "split_here",
          "start_checking_here",
          "testEntry",
          "testInline",
          "vcs_split_on_every_assert",
        }
      ];

      private static readonly HashSet<string> BooleanAttributesToCopy = [
        .. new[] {
          "verify"
        }
      ];

      private static readonly HashSet<string> IntegerAttributesToCopy = [
        .. new[] {
          "subsumption",
          "testInline",
          "timeLimit",
          "vcs_max_cost",
          "vcs_max_keep_going_splits",
          "vcs_max_splits",
          "weight"
        }
      ];

      private static readonly HashSet<string> StringAttributesToCopy = [
        .. new[] {
          "captureState",
          "isolate",
          "error"
        }
      ];

      static ExpressionTranslator() {
        NullaryAttributesToTranslate = new() {
          {
            "isolate_assertions",
            "vcs_split_on_every_assert"
          }
        };
      }

      private QKeyValue TrBooleanAttribute(string name, Expression arg, QKeyValue rest) {
        var boolArg = RemoveLit(TrExpr(arg));
        return boolArg is Boogie.LiteralExpr { IsTrue: true } or Boogie.LiteralExpr { IsFalse: true }
          ? new QKeyValue(arg.Origin, name, new List<object> { boolArg }, rest)
          : rest;
      }

      private QKeyValue TrIntegerAttribute(string name, Expression arg, QKeyValue rest) {
        var intArg = RemoveLit(TrExpr(arg));
        return intArg is Boogie.LiteralExpr { isBigNum: true }
          ? new QKeyValue(arg.Origin, name, new List<object> { intArg }, rest)
          : rest;
      }

      private QKeyValue TrStringAttribute(string name, Expression arg, QKeyValue rest) {
        // pass string literals down to Boogie as string literals, not as their expression translation
        var strArg = arg.AsStringLiteral();
        return strArg is not null
          ? new QKeyValue(arg.Origin, name, new List<object> { strArg }, rest)
          : rest;
      }

      public QKeyValue TrAttributes(Attributes attrs, string skipThisAttribute = null) {
        QKeyValue kv = null;
        var hasNewTimeLimit = Attributes.Contains(attrs, "_timeLimit");
        var hasNewRLimit = Attributes.Contains(attrs, "_rlimit");
        foreach (var attr in attrs.AsEnumerable()) {
          var name = attr.Name;
          if ((name == skipThisAttribute) ||
              // omit the extern attribute when /noExterns option is specified.
              (name is "extern" && options.DisallowExterns) ||
              (name is "timeLimit" && hasNewTimeLimit) ||
              (name is "rlimit" && hasNewRLimit) ||
              (attr is UserSuppliedAtAttribute)
          ) {
            continue;
          }

          if (NullaryAttributesToTranslate.ContainsKey(name) && attr.Args.Count == 0) {
            kv = new QKeyValue(attr.Origin, NullaryAttributesToTranslate[name], new List<object>(), kv);
          } else if (NullaryAttributesToCopy.Contains(name) && attr.Args.Count == 0) {
            kv = new QKeyValue(attr.Origin, name, new List<object>(), kv);
          } else if (BooleanAttributesToCopy.Contains(name) && attr.Args.Count == 1) {
            kv = TrBooleanAttribute(name, attr.Args[0], kv);
          } else if (IntegerAttributesToCopy.Contains(name) && attr.Args.Count == 1) {
            kv = TrIntegerAttribute(name, attr.Args[0], kv);
          } else if (StringAttributesToCopy.Contains(name) && attr.Args.Count == 1) {
            kv = TrStringAttribute(name, attr.Args[0], kv);
          } else if (name is "_timeLimit") {
            kv = TrIntegerAttribute("timeLimit", attr.Args[0], kv);
          } else if (name is "_rlimit") {
            kv = TrIntegerAttribute("rlimit", attr.Args[0], kv);
          } else if (name is "synthesize" or "extern") {
            kv = new QKeyValue(attr.Origin, "extern", new List<object>(), kv);
          } else if (name is "rlimit" && attr.Args.Count == 1) {
            // Values for _rlimit are already in terms of Boogie units (1000 x user-provided value) because they're
            // derived from command-line rlimit settings. Values for rlimit still need to be multiplied.
            if (RemoveLit(TrExpr(attr.Args[0])) is not Boogie.LiteralExpr { isBigNum: true } litExpr) {
              continue;
            }

            var limit = new Boogie.LiteralExpr(
              litExpr.tok,
              BigNum.FromUInt(Boogie.Util.BoundedMultiply((uint)litExpr.asBigNum.ToIntSafe, 1000)),
              litExpr.Immutable);
            kv = new QKeyValue(attr.Origin, name, new List<object> { limit }, kv);
          } else if (name is "resource_limit" && attr.Args.Count == 1) {
            // Do this after the above multiplication because :resource_limit should not be multiplied.
            Expr limit;
            var arg = attr.Args[0];
            var strArg = arg.AsStringLiteral();
            if (strArg != null) {
              if (DafnyOptions.TryParseResourceCount(strArg, out var resourceLimit)) {
                limit = new Boogie.LiteralExpr(attr.Origin, BigNum.FromUInt(resourceLimit), true);
              } else {
                BoogieGenerator.reporter.Error(MessageSource.Verifier, attr.Origin,
                  $"failed to parse resource count: {strArg}");
                continue;
              }
            } else {
              limit = RemoveLit(TrExpr(arg));
            }
            kv = new QKeyValue(attr.Origin, "rlimit", new List<object> { limit }, kv);
          }
        }
        return kv;
      }

      // --------------- help routines ---------------

      public Boogie.Expr IsAlloced(IOrigin tok, Boogie.Expr e) {
        Contract.Requires(HeapExpr != null);
        return BoogieGenerator.IsAlloced(tok, HeapExpr, e);
      }

      public Boogie.Expr GoodRef(IOrigin tok, Boogie.Expr e, Type type) {
        Contract.Requires(tok != null);
        Contract.Requires(e != null);
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);

        // Add $Is and $IsAlloc
        return BoogieGenerator.GetWhereClause(tok, e, type, this, ISALLOC);
      }

      public Expression MakeAllowance(FunctionCallExpr e, CanCallOptions cco = null) {
        Expression allowance = Expression.CreateBoolLiteral(e.Origin, true);
        if (cco is { AnyArguments: true }) {
          return allowance;
        }
        if (!e.Function.IsStatic) {
          var formalThis = new ThisExpr(cco == null ? e.Function : cco.EnclosingFunction);
          allowance = Expression.CreateAnd(allowance, Expression.CreateEq(e.Receiver, formalThis, e.Receiver.Type));
        }
        var formals = cco == null ? e.Function.Ins : cco.EnclosingFunction.Ins;
        for (int i = 0; i < e.Args.Count; i++) {
          Expression ee = e.Args[i];
          Formal ff = formals[i];
          allowance = Expression.CreateAnd(allowance, Expression.CreateEq(ee, Expression.CreateIdentExpr(ff), ff.Type));
        }
        return allowance;
      }

      /// <summary>
      /// Can-call facts for a verification obligation, with closed integer literal
      /// identities available only in that local context. Shared function and type
      /// axioms must use CanCallAssumption instead.
      /// </summary>
      public Expr CanCallAssumptionForVerification(Expression expr, CanCallOptions cco = null) {
        var canCall = CanCallAssumption(expr, cco);
        if (!options.Get(CommonOptionBag.AdditionalAxioms)) {
          return canCall;
        }
        var collector = new LocalIntegerLiteralCollector(this);
        collector.Visit(expr);
        return BplAnd(BplAnd(canCall, IntegerLiteralIdentities(collector.Values)), TwoStateFunctionValueReflexivity(expr));
      }

      /// <summary>
      /// Heap succession is reflexive at the previous heap of each two-state function that "expr" uses as a
      /// value, whose handle is applied in a current heap that may be the same (erniecohen/dafny#94).  These
      /// are instances of reflexivity on good heaps, local to the verification context, as the closed literal
      /// identities are; --additional-axioms only.
      /// </summary>
      private Expr TwoStateFunctionValueReflexivity(Expression expr) {
        var collector = new TwoStateFunctionValueCollector();
        collector.Visit(expr, this);
        Expr facts = Expr.True;
        var heaps = new HashSet<string>();
        foreach (var heap in collector.PreviousHeaps) {
          if (heaps.Add(heap.ToString())) {
            var goodHeap = BoogieGenerator.FunctionCall(heap.tok, BuiltinFunction.IsGoodHeap, null, heap);
            facts = BplAnd(facts, BplImp(goodHeap, BoogieGenerator.HeapSucc(heap, heap)));
          }
        }
        return facts;
      }

      private class TwoStateFunctionValueCollector : TopDownVisitor<ExpressionTranslator> {
        // The previous heaps of the handles, as TrExpr gives them
        public List<Expr> PreviousHeaps { get; } = [];

        protected override bool VisitOneExpr(Expression expr, ref ExpressionTranslator etran) {
          if (expr is OldExpr oldExpr) {
            etran = etran.OldAt(oldExpr.AtLabel);
          } else if (expr is MemberSelectExpr { Member: TwoStateFunction }) {
            PreviousHeaps.Add(etran.Old.HeapExpr);
          }
          return true;
        }
      }

      public Expr IntegerLiteralIdentities(IEnumerable<Expr> arguments) {
        if (!options.Get(CommonOptionBag.AdditionalAxioms)) {
          return Expr.True;
        }
        var values = new SortedSet<BigInteger>();
        foreach (var argument in arguments) {
          CollectIntegerLiteral(argument, values);
        }
        return IntegerLiteralIdentities(values);
      }

      private Expr IntegerLiteralIdentities(SortedSet<BigInteger> values) {
        Expr identities = Expr.True;
        foreach (var value in values) {
          var numeral = new Bpl.LiteralExpr(Token.NoToken, BigNum.FromBigInt(value));
          var literal = BoogieGenerator.FunctionCall(Token.NoToken, BuiltinFunction.LitInt, null, numeral);
          identities = BplAnd(identities, Expr.Eq(literal, numeral));
        }
        return identities;
      }

      private static void CollectIntegerLiteral(Expr argument, SortedSet<BigInteger> values) {
        if (argument is NAryExpr application && application.Fun.FunctionName == "LitInt" &&
            application.Args.Count == 1 && application.Args[0] is Bpl.LiteralExpr { isBigNum: true } numeral) {
          values.Add(numeral.asBigNum.ToBigInteger);
        }
      }

      private class LocalIntegerLiteralCollector(ExpressionTranslator etran) : BottomUpVisitor {
        // This set belongs to one emitted assumption. There is no deduplication
        // across branches, obligations or declarations where a fact may be absent.
        public SortedSet<BigInteger> Values { get; } = [];

        protected override void VisitOneExpr(Expression expr) {
          if (expr is FunctionCallExpr call) {
            for (var i = 0; i < call.Args.Count; i++) {
              var actual = call.Args[i];
              var argument = etran.BoogieGenerator.AdaptBoxing(etran.GetToken(call), etran.TrExpr(actual),
                Cce.NonNull(actual.Type), call.Function.Ins[i].Type);
              CollectIntegerLiteral(argument, Values);
            }
          }
        }
      }

      public Expr CanCallAssumption(Expression expr, CanCallOptions cco = null) {
        Contract.Requires(expr != null);
        Contract.Requires(this != null);
        Contract.Requires(BoogieGenerator.Predef != null);
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);
        cco ??= selfCallAllowance;

        if (expr is LiteralExpr || expr is ThisExpr || expr is IdentifierExpr || expr is WildcardExpr || expr is BoogieWrapper) {
          return Boogie.Expr.True;
        } else if (expr is DisplayExpression) {
          DisplayExpression e = (DisplayExpression)expr;
          return CanCallAssumption(e.Elements, cco);
        } else if (expr is MapDisplayExpr) {
          MapDisplayExpr e = (MapDisplayExpr)expr;
          List<Expression> l = [];
          foreach (MapDisplayEntry p in e.Elements) {
            l.Add(p.A); l.Add(p.B);
          }
          return CanCallAssumption(l, cco);
        } else if (expr is MemberSelectExpr) {
          MemberSelectExpr e = (MemberSelectExpr)expr;
          var r = CanCallAssumption(e.Obj, cco);
          if (e.Member is DatatypeDestructor) {
            var dtor = (DatatypeDestructor)e.Member;
            if (dtor.EnclosingCtors.Count == dtor.EnclosingCtors[0].EnclosingDatatype.Ctors.Count) {
              // Every constructor has this destructor; might as well assume that here.
              var correctConstructor = BplOr(dtor.EnclosingCtors.ConvertAll(
                ctor => FunctionCall(e.Origin, ctor.QueryField.FullSanitizedName, Boogie.Type.Bool, TrExpr(e.Obj))));
              r = BplAnd(r, correctConstructor);
            }
          } else if (e.Member is ConstantField { Rhs: { } rhs } && BoogieGenerator.RevealedInScope(e.Member) &&
                     !(_the_heap_expr == null && NeedsHeap(rhs))) {
            // A translator without a heap (the axioms of a function that reads nothing) cannot state the
            // facts of a right-hand side that reads the heap, so it does not inline one.  Such a right-hand
            // side fails its own reads check, except in ghost uses of an arrow's requires or reads.
            // The type arguments are substituted too: the right-hand side is stated in terms of the enclosing
            // type's type parameters, which are not in scope here.
            r = CanCallAssumption(Substitute(rhs, e.Obj, new Dictionary<IVariable, Expression>(), e.TypeArgumentSubstitutionsWithParents()),
              options.Get(CommonOptionBag.ConsistentObligationChecks) ? cco : null);
          }
          return r;
        } else if (expr is SeqSelectExpr) {
          SeqSelectExpr e = (SeqSelectExpr)expr;
          Boogie.Expr total = CanCallAssumption(e.Seq, cco);
          if (e.E0 != null) {
            total = BplAnd(total, CanCallAssumption(e.E0, cco));
          }
          if (e.E1 != null) {
            total = BplAnd(total, CanCallAssumption(e.E1, cco));
          }
          return total;
        } else if (expr is MultiSelectExpr) {
          MultiSelectExpr e = (MultiSelectExpr)expr;
          return CanCallAssumption((IEnumerable<Expression>)e.Indices, cco, CanCallAssumption(e.Array, cco));
        } else if (expr is SeqUpdateExpr) {
          SeqUpdateExpr e = (SeqUpdateExpr)expr;
          Boogie.Expr total = CanCallAssumption(e.Seq, cco);
          total = BplAnd(total, CanCallAssumption(e.Index, cco));
          total = BplAnd(total, CanCallAssumption(e.Value, cco));
          return total;

        } else if (expr is ApplyExpr) {
          ApplyExpr e = (ApplyExpr)expr;

          Func<Expression, Boogie.Expr> TrArg = arg => {
            Boogie.Expr inner = TrExpr(arg);
            if (ModeledAsBoxType(arg.Type)) {
              return inner;
            } else if (BoogieGenerator.CarriesNewtypeTag(arg.Type)) {
              return BoxIfNecessary(arg.Origin, inner, arg.Type);
            } else {
              return BoogieGenerator.FunctionCall(arg.Origin, BuiltinFunction.Box, null, inner);
            }
          };

          // A translator without a heap (the axioms of a function that reads nothing) reaches an application
          // here through the right-hand side of a constant it reads.  A total arrow's precondition does not
          // depend on the heap, so it is stated in $OneHeap, as its application is (HeapExprForArrow).  The
          // right-hand side is not inlined if it applies any other arrow (NeedsHeap), so the fallback to true
          // below, which only weakens the assumption, is a safeguard.
          var heap = HeapExpr ?? (e.Function.Type.IsArrowTypeWithoutReadEffects ? BoogieGenerator.NewOneHeapExpr(e.Origin) : null);
          var args = Concat(
            Map(e.Function.Type.AsArrowType.TypeArgs, BoogieGenerator.TypeToTy),
            Cons(heap,
              Cons(TrExpr(e.Function),
                e.Args.ConvertAll(arg => TrArg(arg)))));

          var requiresk = heap == null ? Boogie.Expr.True
            : options.Get(CommonOptionBag.ConsistentObligationChecks)
            ? BoogieGenerator.HigherOrderRequirement(e.Origin, e.Args.Count, args)
            : FunctionCall(e.Origin, Requires(e.Args.Count), Boogie.Type.Bool, args);
          var facts = BplAnd(
            BplAnd(
              Cons(CanCallAssumption(e.Function, cco),
                e.Args.ConvertAll(ee => CanCallAssumption(ee, cco)))),
            requiresk);
          var resultCarrier = e.Type.NormalizeToAncestorType();
          if (cco is { ArrowAllocationFacts: true } &&
              (resultCarrier.MayInvolveReferences || resultCarrier.IsArrowType)) {
            facts = BplAnd(facts, ArrowApplicationAllocationFact(e));
            facts = BplAnd(facts, PureArrowApplicationAllocationFact(e));
          }
          return facts;

        } else if (expr is FunctionCallExpr) {
          FunctionCallExpr e = (FunctionCallExpr)expr;
          Boogie.Expr r = CanCallAssumption(e.Receiver, cco);
          r = BplAnd(r, CanCallAssumption(e.Args, cco));
          if (!(e.Function is SpecialFunction) && !IsCoRecursiveFunctionCall(e)) {
            Boogie.IdentifierExpr canCallFuncID = new Boogie.IdentifierExpr(expr.Origin, e.Function.FullSanitizedName + "#canCall", Boogie.Type.Bool);
            List<Boogie.Expr> args = FunctionInvocationArguments(e, null, null);
            Boogie.Expr canCallFuncAppl = new Boogie.NAryExpr(BoogieGenerator.GetToken(expr), new Boogie.FunctionCall(canCallFuncID), args);
            var add = cco != null && cco.MakeAllowance(e.Function) ? Boogie.Expr.Or(TrExpr(MakeAllowance(e, cco)), canCallFuncAppl) : canCallFuncAppl;
            if (cco is { RestrictsCalls: true }) {
              add = BoogieGenerator.WhereCallIsPossible(e, this, cco, add);
            }
            r = BplAnd(r, add);
          }
          return r;
        } else if (expr is DatatypeValue) {
          DatatypeValue dtv = (DatatypeValue)expr;
          return CanCallAssumption(dtv.Arguments, cco);
        } else if (expr is SeqConstructionExpr) {
          var e = (SeqConstructionExpr)expr;
          // CanCallAssumption[[ seq(n, init) ]] =
          //     CanCallAssumption[[ n ]] &&
          //     CanCallAssumption[[ init ]] &&
          //     var initF := init; // necessary, in order to use init(i) in trigger, since it may contain quantifiers
          //     (forall i: int
          //         { initF(i) }
          //         0 <= i < n ==>
          //             CanCallAssumption[[ init(i) ]])

          var varNameGen = BoogieGenerator.CurrentIdGenerator.NestedFreshIdGenerator("seqinit$");
          var indexVar = new Bpl.BoundVariable(e.Origin, new Bpl.TypedIdent(e.Origin, varNameGen.FreshId("#i"), Bpl.Type.Int));
          var index = new Bpl.IdentifierExpr(e.Origin, indexVar);
          var indexRange = BplAnd(Bpl.Expr.Le(Bpl.Expr.Literal(0), index), Bpl.Expr.Lt(index, TrExpr(e.N)));
          var initFVar = new Bpl.BoundVariable(e.Origin, new Bpl.TypedIdent(e.Origin, varNameGen.FreshId("#f"), Predef.HandleType));

          var initF = new Bpl.IdentifierExpr(e.Origin, initFVar);

          var dafnyInitApplication = new ApplyExpr(e.Origin, e.Initializer,
            [new BoogieWrapper(index, Type.Int)],
            Token.NoToken) {
            Type = e.Initializer.Type.AsArrowType.Result
          };
          // Keep the self-call allowance (#166), without the arrow allocation facts that
          // this site omitted before, as for the body of an exact let.
          var canCall = CanCallAssumption(dafnyInitApplication,
            options.Get(CommonOptionBag.ConsistentObligationChecks) ? cco : cco?.WithoutArrowAllocationFacts());

          dafnyInitApplication = new ApplyExpr(e.Origin, new BoogieWrapper(initF, e.Initializer.Type),
            [new BoogieWrapper(index, Type.Int)],
            Token.NoToken) {
            Type = e.Initializer.Type.AsArrowType.Result
          };
          var apply = TrExpr(dafnyInitApplication);

          var tr = new Bpl.Trigger(e.Origin, true, new List<Bpl.Expr> { apply });
          var ccaInit = new Bpl.ForallExpr(e.Origin, [indexVar], tr, BplImp(indexRange, canCall));
          var rhsAppliedToIndex = new Bpl.LetExpr(e.Origin, [initFVar],
            [TrExpr(e.Initializer)], null, ccaInit);

          return BplAnd(BplAnd(CanCallAssumption(e.N, cco), CanCallAssumption(e.Initializer, cco)), rhsAppliedToIndex);

        } else if (expr is MultiSetFormingExpr) {
          MultiSetFormingExpr e = (MultiSetFormingExpr)expr;
          return CanCallAssumption(e.E, cco);
        } else if (expr is OldExpr) {
          var e = (OldExpr)expr;
          return OldAt(e.AtLabel).CanCallAssumption(e.Expr, cco?.InOld());
        } else if (expr is UnchangedExpr) {
          var e = (UnchangedExpr)expr;
          Boogie.Expr be = Boogie.Expr.True;
          foreach (var fe in e.Frame) {
            be = BplAnd(be, CanCallAssumption(fe.E, cco));
          }
          return be;
        } else if (expr is UnaryExpr) {
          var e = (UnaryExpr)expr;
          return CanCallAssumption(e.E, cco);
        } else if (expr is BinaryExpr binaryExpr) {
          return BinaryExprCanCallAssumption(binaryExpr, cco);
        } else if (expr is TernaryExpr) {
          var e = (TernaryExpr)expr;
          return BplAnd(CanCallAssumption(e.E0, cco), BplAnd(CanCallAssumption(e.E1, cco), CanCallAssumption(e.E2, cco)));

        } else if (expr is LetExpr letExpr) {
          return LetCanCallAssumption(letExpr, cco);

        } else if (expr is LambdaExpr lambda) {
          return BplAnd(LambdaCanCallAssumption(lambda, cco), LambdaAllocation(lambda));

        } else if (expr is ComprehensionExpr) {
          var e = (ComprehensionExpr)expr;
          if (e is QuantifierExpr q && q.SplitQuantifier != null) {
            return CanCallAssumption(q.SplitQuantifierExpression, cco);
          }

          // Determine the CanCall's for the range and term
          var canCall = ComprehensionBodyCanCalls(e, cco);
          if (e is MapComprehension { IsGeneralMapComprehension: true } mc) {
            canCall = BplAnd(canCall, BplImp(TrExpr(e.Range), CanCallAssumption(mc.TermLeft, cco)));
          }
          // Create a list of all possible bound variables
          var bvarsAndAntecedents = TrBoundVariables_SeparateWhereClauses(e.BoundVars, RestrictsOldDomains);
          var possiblyEmpty = new HashSet<Boogie.Variable>(e.BoundVars.Zip(bvarsAndAntecedents)
            .Where(pair => !pair.First.Type.IsNonempty).Select(pair => pair.Second.Item1));
          // Produce the quantified CanCall expression, with a suitably reduced set of bound variables
          var tr = BoogieGenerator.TrTrigger(this, e.Attributes, expr.Origin);
          var childFacts = BplForallTrim(bvarsAndAntecedents, tr, canCall, possiblyEmpty);
          childFacts = AddFiniteComprehensionCanCallTrigger(e, bvarsAndAntecedents, childFacts);
          if (e is MapComprehension { IsGeneralMapComprehension: true } generalMap) {
            childFacts = BplAnd(childFacts, DefineMapSelectedWitnesses(generalMap));
          }
          return BplAnd(childFacts, FiniteCollectionDefinition(e));

        } else if (expr is StmtExpr) {
          var e = (StmtExpr)expr;
          if (e.LemmaBindingCall is { } lemmaBindingCall) {
            // The fact that says something of the results of the lemma comes from the call statement, where it is
            // justified, and not from the result expressions.
            return BplAnd(BoogieGenerator.LemmaBindingCanCall(lemmaBindingCall, this) ?? Boogie.Expr.True, CanCallAssumption(e.E, cco));
          }
          return CanCallAssumption(e.E, cco);
        } else if (expr is LemmaResultExpr lemmaResultExpr) {
          return CanCallAssumption(lemmaResultExpr.SubExpressions, cco);
        } else if (expr is ITEExpr) {
          ITEExpr e = (ITEExpr)expr;
          Boogie.Expr total = CanCallAssumption(e.Test, cco);
          Boogie.Expr test = TrExpr(e.Test);
          total = BplAnd(total, BplImp(test, CanCallAssumption(e.Thn, cco)));
          total = BplAnd(total, BplImp(Boogie.Expr.Not(test), CanCallAssumption(e.Els, cco)));
          return total;
        } else if (expr is DecreasesByExpr decreasesBy) {
          return BplAnd(CanCallAssumption(decreasesBy.Order, cco), CanCallAssumption(decreasesBy.ResolvedExpression, cco));
        } else if (expr is ConcreteSyntaxExpression) {
          var e = (ConcreteSyntaxExpression)expr;
          return CanCallAssumption(e.ResolvedExpression, cco);
        } else if (expr is NestedMatchExpr nestedMatchExpr) {
          return CanCallAssumption(nestedMatchExpr.Flattened, cco);
        } else if (expr is BoogieFunctionCall) {
          var e = (BoogieFunctionCall)expr;
          return CanCallAssumption(e.Args, cco);
        } else if (expr is MatchExpr) {
          var e = (MatchExpr)expr;
          var ite = DesugarMatchExpr(e);
          return CanCallAssumption(ite, cco);
        } else if (expr is BoxingCastExpr) {
          var e = (BoxingCastExpr)expr;
          return CanCallAssumption(e.E, cco);
        } else if (expr is UnboxingCastExpr) {
          var e = (UnboxingCastExpr)expr;
          return CanCallAssumption(e.E, cco);
        } else if (expr is DecreasesToExpr decreasesToExpr) {
          var oldCanCall = CanCallAssumption(decreasesToExpr.OldExpressions.ToList(), cco);
          var newCanCall = CanCallAssumption(decreasesToExpr.NewExpressions.ToList(), cco);
          return BplAnd(oldCanCall, newCanCall);
        } else if (expr is FieldLocation fieldLocation) {
          return Expr.True;
        } else if (expr is IndexFieldLocation indexFieldLocation) {
          return CanCallAssumption(indexFieldLocation.Indices, cco);
        } else if (expr is LocalsObjectExpression) {
          return Expr.True;
        } else {
          Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected expression
        }
      }

      /// <summary>
      /// The can-call facts of the range and the term of "e", over its bound variables.  Such facts are justified by
      /// the well-formedness check, which is made for the quantifier as the program has it.  If trigger selection
      /// changed the quantifier so that some of its calls may have lost their guards, the facts come from the source,
      /// for the values of the additional bound variables that their definitions give
      /// (https://github.com/erniecohen/dafny/issues/847).
      /// </summary>
      internal Expr ComprehensionBodyCanCalls(ComprehensionExpr e, CanCallOptions cco = null) {
        return SourceToUseForCanCalls(e, cco) is { } source
          ? SourceCanCalls(source, cco)
          : RangeAndTermCanCalls(e.Range, e.Term, cco);
      }

      /// <summary>
      /// The source of "e" if the can-call facts of "e" must be taken from it, and otherwise null.  A definition that
      /// calls nothing puts no fact in front of the guards, so then the rewritten quantifier will do.
      /// </summary>
      internal QuantifierSource SourceToUseForCanCalls(ComprehensionExpr e, CanCallOptions cco = null) {
        if (options.Get(CommonOptionBag.LegacyRewrittenQuantifierCanCalls) || e is not QuantifierExpr { Source: { } source }) {
          return null;
        }
        var definitionsHaveFacts = source.Definitions != null &&
          CanCallAssumption(source.Definitions, cco) is not Bpl.LiteralExpr { IsTrue: true };
        return source.Reordered || definitionsHaveFacts ? source : null;
      }

      internal Expr SourceCanCalls(QuantifierSource source, CanCallOptions cco = null) {
        var facts = RangeAndTermCanCalls(source.Range, source.Term, cco);
        return source.Definitions == null ? facts : BplImp(TrExpr(source.Definitions), facts);
      }

      private Expr RangeAndTermCanCalls(Expression range, Expression term, CanCallOptions cco) {
        var canCall = CanCallAssumption(term, cco);
        return range == null ? canCall : BplAnd(CanCallAssumption(range, cco), BplImp(TrExpr(range), canCall));
      }

      public Expr CanCallAssumption(IEnumerable<Expression> exprs, CanCallOptions cco, Expr init = null) {
        Contract.Requires(this != null);
        Contract.Requires(exprs != null);
        Contract.Ensures(Contract.Result<Boogie.Expr>() != null);

        Boogie.Expr total = init ?? Boogie.Expr.True;
        foreach (Expression e in exprs) {
          Contract.Assert(e != null);
          total = BplAnd(total, CanCallAssumption(e, cco));
        }
        return total;
      }
    }

    public class CanCallOptions {
      public bool SkipIsA;
      public readonly bool ArrowAllocationFacts;

      public readonly Function EnclosingFunction; // self-call allowance is applied to the enclosing function
      public readonly bool SelfCallAllowanceAlsoForOverride;
      public readonly bool AnyArguments; // the self-call allowance covers calls with any arguments

      // Whether the can-call facts are only about arguments that have the types of the parameters, that are allocated in
      // the state of the call, if that is an old one, and for which the precondition holds. See CanCallsHoldAnywhere.
      public bool RestrictsCalls { get; init; }
      public bool InOldState { get; private init; }

      public CanCallOptions InOld() {
        return !RestrictsCalls || InOldState ? this :
          new CanCallOptions(SkipIsA, EnclosingFunction, SelfCallAllowanceAlsoForOverride, ArrowAllocationFacts, AnyArguments) {
            RestrictsCalls = true, InOldState = true
          };
      }

      public bool MakeAllowance(Function f) {
        return f == EnclosingFunction || (SelfCallAllowanceAlsoForOverride && f == EnclosingFunction.OverriddenFunction);
      }

      public CanCallOptions WithArrowAllocationFacts() {
        return ArrowAllocationFacts ? this :
          new CanCallOptions(SkipIsA, EnclosingFunction, SelfCallAllowanceAlsoForOverride, true, AnyArguments) {
            RestrictsCalls = RestrictsCalls, InOldState = InOldState
          };
      }

      public CanCallOptions WithoutArrowAllocationFacts() {
        return ArrowAllocationFacts ?
          new CanCallOptions(SkipIsA, EnclosingFunction, SelfCallAllowanceAlsoForOverride, false, AnyArguments) {
            RestrictsCalls = RestrictsCalls, InOldState = InOldState
          } : this;
      }

      public CanCallOptions(bool skipIsA, Function enclosingFunction, bool selfCallAllowanceAlsoForOverride = false,
        bool arrowAllocationFacts = false, bool anyArguments = false) {
        Contract.Assert(!selfCallAllowanceAlsoForOverride ||
                        (enclosingFunction.OverriddenFunction != null &&
                         enclosingFunction.Ins.Count == enclosingFunction.OverriddenFunction.Ins.Count));
        this.SkipIsA = skipIsA;
        this.ArrowAllocationFacts = arrowAllocationFacts;
        this.EnclosingFunction = enclosingFunction;
        this.SelfCallAllowanceAlsoForOverride = selfCallAllowanceAlsoForOverride;
        this.AnyArguments = anyArguments;
      }
    }
  }
}
