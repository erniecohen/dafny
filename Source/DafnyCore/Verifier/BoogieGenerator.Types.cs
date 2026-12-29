using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Reflection;
using System.Runtime.CompilerServices;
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

namespace Microsoft.Dafny;

public partial class BoogieGenerator {


  private void AddArrowTypeAxioms(ArrowTypeDecl ad) {
    Contract.Requires(ad != null);
    var arity = ad.Arity;
    var tok = ad.Origin;

    // [Heap, Box, ..., Box]
    var map_args = Cons(Predef.HeapType, Map(Enumerable.Range(0, arity), i => Predef.BoxType));
    // [Heap, Box, ..., Box] Box
    var apply_ty = new Bpl.MapType(tok, [], map_args, Predef.BoxType);
    // [Heap, Box, ..., Box] Bool
    var requires_ty = new Bpl.MapType(tok, [], map_args, Bpl.Type.Bool);
    // Set Box
    var objset_ty = TrType(program.SystemModuleManager.ObjectSetType());
    // [Heap, Box, ..., Box] (Set Box)
    var reads_ty = new Bpl.MapType(tok, [], map_args, objset_ty);

    {
      // function HandleN([Heap, Box, ..., Box] Box, [Heap, Box, ..., Box] Bool) : HandleType
      var res = BplFormalVar(null, Predef.HandleType, true);
      var arg = new List<Bpl.Variable> {
          BplFormalVar(null, apply_ty, true),
          BplFormalVar(null, requires_ty, true),
          BplFormalVar(null, reads_ty, true)
        };
      var declaration = new Bpl.Function(Token.NoToken, Handle(arity), arg, res);
      sink.AddTopLevelDeclaration(declaration);
    }

    Action<Function, string, Bpl.Type> SelectorFunction = (dafnyFunction, name, t) => {
      var args = new List<Bpl.Variable>();
      MapM(Enumerable.Range(0, arity + 1), i => args.Add(BplFormalVar(null, Predef.Ty, true)));
      args.Add(BplFormalVar(null, Predef.HeapType, true));
      args.Add(BplFormalVar(null, Predef.HandleType, true));
      MapM(Enumerable.Range(0, arity), i => args.Add(BplFormalVar(null, Predef.BoxType, true)));
      var boogieFunction = new Bpl.Function(Token.NoToken, name, args, BplFormalVar(null, t, false));
      if (dafnyFunction != null) {
        declarationMapping[dafnyFunction] = boogieFunction;
      }
      sink.AddTopLevelDeclaration(boogieFunction);
    };

    // function ApplyN(Ty, ... Ty, HandleType, Heap, Box, ..., Box) : Box
    if (arity != 1) {  // Apply1 is already declared in DafnyPrelude.bpl
      SelectorFunction(null, Apply(arity), Predef.BoxType);
    }
    // function RequiresN(Ty, ... Ty, HandleType, Heap, Box, ..., Box) : Bool
    SelectorFunction(ad.Requires, Requires(arity), Bpl.Type.Bool);
    // function ReadsN(Ty, ... Ty, HandleType, Heap, Box, ..., Box) : Set Box
    SelectorFunction(ad.Reads, Reads(arity), objset_ty);

    {
      // forall t1, .., tN+1 : Ty, p: [Heap, Box, ..., Box] Box, heap : Heap, b1, ..., bN : Box
      //      :: ApplyN(t1, .. tN+1, heap, HandleN(h, r, rd), b1, ..., bN) == h[heap, b1, ..., bN]
      //      :: RequiresN(t1, .. tN+1, heap, HandleN(h, r, rd), b1, ..., bN) <== r[heap, b1, ..., bN]
      //      :: ReadsN(t1, .. tN+1, heap, HandleN(h, r, rd), b1, ..., bN) == rd[heap, b1, ..., bN]
      Action<string, Bpl.Type, string, Bpl.Type, string, Bpl.Type> SelectorSemantics = (selector, selectorTy, selectorVar, selectorVarTy, precond, precondTy) => {
        Contract.Assert((precond == null) == (precondTy == null));
        var bvars = new List<Bpl.Variable>();

        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvars));

        var heap = BplBoundVar("heap", Predef.HeapType, bvars);

        var handleargs = new List<Bpl.Expr> {
            BplBoundVar("h", apply_ty, bvars),
            BplBoundVar("r", requires_ty, bvars),
            BplBoundVar("rd", reads_ty, bvars)
          };

        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvars));

        var lhsargs = Concat(types, Cons(heap, Cons(FunctionCall(tok, Handle(arity), Predef.HandleType, handleargs), boxes)));
        Bpl.Expr lhs = FunctionCall(tok, selector, selectorTy, lhsargs);
        Func<Bpl.Expr, Bpl.Expr> pre = x => x;
        if (precond != null) {
          pre = x => FunctionCall(tok, precond, precondTy, lhsargs);
        }

        Bpl.Expr rhs = new Bpl.NAryExpr(tok, new Bpl.MapSelect(tok, arity + 1),
          Cons(new Bpl.IdentifierExpr(tok, selectorVar, selectorVarTy), Cons(heap, boxes)));
        Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> op = Bpl.Expr.Eq;
        if (selectorVar == "rd") {
          var bx = BplBoundVar("bx", Predef.BoxType, bvars);
          lhs = IsSetMember(tok, lhs, bx, true);
          rhs = IsSetMember(tok, rhs, bx, true);
          // op = BplImp;
        }
        if (selectorVar == "r") {
          op = (u, v) => BplImp(v, u);
        }
        AddOtherDefinition(GetOrCreateTypeConstructor(ad), new Axiom(tok,
          BplForall(bvars, BplTrigger(lhs), op(lhs, rhs))));
      };
      SelectorSemantics(Apply(arity), Predef.BoxType, "h", apply_ty, Requires(arity), requires_ty);
      SelectorSemantics(Requires(arity), Bpl.Type.Bool, "r", requires_ty, null, null);
      SelectorSemantics(Reads(arity), objset_ty, "rd", reads_ty, null, null);
      if (FunctionDomainTags) {
        AddTaggedHandleAxioms(ad, apply_ty, requires_ty, reads_ty, objset_ty);
      }

      // function {:inline true}
      //   FuncN._requires#canCall(G...G G: Ty, H:Heap, f:Handle, x ... x :Box): bool
      //   { true }
      // + similar for Reads
      Action<string, Function> UserSelectorFunction = (fname, f) => {
        var formals = new List<Bpl.Variable>();
        var rhsargs = new List<Bpl.Expr>();

        MapM(Enumerable.Range(0, arity + 1), i => rhsargs.Add(BplFormalVar("t" + i, Predef.Ty, true, formals)));

        var heap = BplFormalVar("heap", Predef.HeapType, true, formals);
        rhsargs.Add(heap);
        rhsargs.Add(BplFormalVar("f", Predef.HandleType, true, formals));

        MapM(Enumerable.Range(0, arity), i => rhsargs.Add(BplFormalVar("bx" + i, Predef.BoxType, true, formals)));

        sink.AddTopLevelDeclaration(
          new Bpl.Function(f.Origin, f.FullSanitizedName + "#canCall", [], formals,
            BplFormalVar(null, Bpl.Type.Bool, false), null,
            InlineAttribute(f.Origin)) {
            Body = Bpl.Expr.True
          });
      };

      UserSelectorFunction(Requires(ad.Arity), ad.Requires);
      UserSelectorFunction(Reads(ad.Arity), ad.Reads);

      // frame axiom
      /*

        forall t0..tN+1 : Ty, h0, h1 : Heap, f : Handle, bx1 .. bxN : Box,
          HeapSucc(h0, h1) && GoodHeap(h0) && GoodHeap(h1)
          && Is[&IsAllocBox](bxI, tI, h0)              // in h0, not hN
          && Is[&IsAlloc](f, Func(t1,..,tN, tN+1), h0) // in h0, not hN
          &&
          (forall o : ref::
               o != null [&& h0[o, alloc] && h1[o, alloc] &&]
               Reads(h,hN,bxs)[Box(o)]             // for hN in h0 and h1
            ==> h0[o,field] == h1[o,field])
        ==>  Reads(..h0..) == Reads(..h1..)
         AND Requires(f,h0,bxs) == Requires(f,h1,bxs) // which is needed for the next
         AND  Apply(f,h0,bxs) == Apply(f,h0,bxs)

         The [...] expressions are omitted for /allocated:0 and /allocated:1:
           - in these modes, functions are pure values and IsAlloc of a function is trivially true
           - o may be unallocated even if f reads it, so we require a stronger condition that
             even fields of *unallocated* objects o are unchanged from h0 to h1
           - given this stronger condition, we can say that f(bx1...bxN) does not change from h0 to h1
             even if some of bx1...bxN are unallocated
           - it's harder to satisfy the stronger condition, but two cases are nevertheless useful:
             1) f has an empty reads clause
             2) f explictly states that everything is its reads clause is allocated
       */
      {
        var bvars = new List<Bpl.Variable>();

        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvars));

        var h0 = BplBoundVar("h0", Predef.HeapType, bvars);
        var h1 = BplBoundVar("h1", Predef.HeapType, bvars);
        var heapSucc = HeapSucc(h0, h1);
        var goodHeaps = BplAnd(
          FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h0),
          FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h1));

        var f = BplBoundVar("f", Predef.HandleType, bvars);
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvars));

        var isness = BplAnd(
          Snoc(Map(Enumerable.Range(0, arity), i =>
            BplAnd(MkIs(boxes[i], types[i], true), Bpl.Expr.True)),
          BplAnd(MkIs(f, ClassTyCon(ad, types)), Bpl.Expr.True)));

        Action<Bpl.Expr, string> AddFrameForFunction = (hN, fname) => {

          // inner forall vars
          var ivars = new List<Bpl.Variable>();
          var o = BplBoundVar("o", Predef.RefType, ivars);
          var fld = BplBoundVar("fld", Predef.FieldName(tok), ivars);

          var inner_forall = new Bpl.ForallExpr(tok, [], ivars, BplImp(
            BplAnd(
              Bpl.Expr.Neq(o, Predef.Null),
              // Note, the MkIsAlloc conjunct of "isness" implies that everything in the reads frame is allocated in "h0", which by HeapSucc(h0,h1) also implies the frame is allocated in "h1"
              IsSetMember(tok,
                FunctionCall(tok, Reads(ad.Arity), objset_ty, Concat(types, Cons(hN, Cons(f, boxes)))),
                FunctionCall(tok, BuiltinFunction.Box, null, o),
                true)
            ),
            Bpl.Expr.Eq(ReadHeap(tok, h0, o, fld), ReadHeap(tok, h1, o, fld))));

          Func<Bpl.Expr, Bpl.Expr> fn = h => FunctionCall(tok, fname, Bpl.Type.Bool, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));

          sink.AddTopLevelDeclaration(new Axiom(tok,
            BplForall(bvars,
              new Bpl.Trigger(tok, true, new List<Bpl.Expr> { heapSucc, fn(h1) }),
              BplImp(
                BplAnd(BplAnd(BplAnd(heapSucc, goodHeaps), isness), inner_forall),
                Bpl.Expr.Eq(fn(h0), fn(h1)))), "frame axiom for " + fname));
        };

        AddFrameForFunction(h0, Reads(ad.Arity));
        AddFrameForFunction(h1, Reads(ad.Arity));
        AddFrameForFunction(h0, Requires(ad.Arity));
        AddFrameForFunction(h1, Requires(ad.Arity));
        AddFrameForFunction(h0, Apply(ad.Arity));
        AddFrameForFunction(h1, Apply(ad.Arity));
      }

      /* axiom (forall T..: Ty, heap: Heap, f: HandleType, bx..: Box ::
       *   { ReadsN(T.., $OneHeap, f, bx..), $IsGoodHeap(heap) }
       *   { ReadsN(T.., heap, f, bx..) }
       *   $IsGoodHeap(heap) && Is...(f...bx...) ==>
       *   Set#Equal(ReadsN(T.., OneHeap, f, bx..), EmptySet) == Set#Equal(ReadsN(T.., heap, f, bx..), EmptySet));
       */
      {
        var bvars = new List<Bpl.Variable>();
        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvars));
        var oneheap = NewOneHeapExpr(tok);
        var h = BplBoundVar("heap", Predef.HeapType, bvars);
        var f = BplBoundVar("f", Predef.HandleType, bvars);
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvars));

        var goodHeap = FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h);

        var isness = BplAnd(
          Snoc(Map(Enumerable.Range(0, arity), i =>
            BplAnd(MkIs(boxes[i], types[i], true), Bpl.Expr.True)),
          BplAnd(MkIs(f, ClassTyCon(ad, types)), Bpl.Expr.True)));

        var readsOne = FunctionCall(tok, Reads(arity), objset_ty, Concat(types, Cons(oneheap, Cons(f, boxes))));
        var readsH = FunctionCall(tok, Reads(arity), objset_ty, Concat(types, Cons(h, Cons(f, boxes))));
        var empty = FunctionCall(tok, BuiltinFunction.SetEmpty, Predef.BoxType);
        var readsNothingOne = FunctionCall(tok, BuiltinFunction.SetEqual, null, readsOne, empty);
        var readsNothingH = FunctionCall(tok, BuiltinFunction.SetEqual, null, readsH, empty);

        sink.AddTopLevelDeclaration(new Axiom(tok, BplForall(bvars,
          new Bpl.Trigger(tok, true, new List<Bpl.Expr> { readsOne, goodHeap },
          new Bpl.Trigger(tok, true, new List<Bpl.Expr> { readsH })),
          BplImp(
            BplAnd(goodHeap, isness),
            BplIff(readsNothingOne, readsNothingH))),
          string.Format("empty-reads property for {0} ", Reads(arity))));
      }

      /* axiom (forall T..: Ty, heap: Heap, f: HandleType, bx..: Box ::
       *   { RequiresN(T.., OneHeap, f, bx..), $IsGoodHeap(heap) }
       *   { RequiresN(T.., heap, f, bx..) }
       *   $IsGoodHeap(heap) && Is...(f...bx...) &&
       *   Set#Equal(ReadsN(T.., OneHeap, f, bx..), EmptySet)
       *   ==>
       *   RequiresN(T.., OneHeap, f, bx..) == RequiresN(T.., heap, f, bx..));
       */
      {
        var bvars = new List<Bpl.Variable>();
        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvars));
        var oneheap = NewOneHeapExpr(tok);
        var h = BplBoundVar("heap", Predef.HeapType, bvars);
        var f = BplBoundVar("f", Predef.HandleType, bvars);
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvars));

        var goodHeap = FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h);

        var isness = BplAnd(
          Snoc(Map(Enumerable.Range(0, arity), i =>
            BplAnd(MkIs(boxes[i], types[i], true), Bpl.Expr.True)),
          BplAnd(MkIs(f, ClassTyCon(ad, types)), Bpl.Expr.True)));

        var readsOne = FunctionCall(tok, Reads(arity), objset_ty, Concat(types, Cons(oneheap, Cons(f, boxes))));
        var empty = FunctionCall(tok, BuiltinFunction.SetEmpty, Predef.BoxType);
        var readsNothingOne = FunctionCall(tok, BuiltinFunction.SetEqual, null, readsOne, empty);

        var requiresOne = FunctionCall(tok, Requires(arity), Bpl.Type.Bool, Concat(types, Cons(oneheap, Cons(f, boxes))));
        var requiresH = FunctionCall(tok, Requires(arity), Bpl.Type.Bool, Concat(types, Cons(h, Cons(f, boxes))));

        sink.AddTopLevelDeclaration(new Axiom(tok, BplForall(bvars,
          new Bpl.Trigger(tok, true, new List<Bpl.Expr> { requiresOne, goodHeap },
          new Bpl.Trigger(tok, true, new List<Bpl.Expr> { requiresH })),
          BplImp(
            BplAnd(BplAnd(goodHeap, isness), readsNothingOne),
            Bpl.Expr.Eq(requiresOne, requiresH))),
          string.Format("empty-reads property for {0}", Requires(arity))));
      }

      // $Is and $IsAlloc axioms
      /*
        axiom (forall f: HandleType, t0: Ty, t1: Ty ::
          { $Is(f, Tclass._System.___hFunc1(t0, t1)) }
          $Is(f, Tclass._System.___hFunc1(t0, t1))
             <==> (forall h: Heap, bx0: Box ::
               { Apply1(t0, t1, f, h, bx0) }
               $IsGoodHeap(h) && $IsBox(bx0, t0)
               && precondition of f(bx0) holds in h
               ==> $IsBox(Apply1(t0, t1, f, h, bx0), t1)));
      */
      {
        var bvarsOuter = new List<Bpl.Variable>();
        var f = BplBoundVar("f", Predef.HandleType, bvarsOuter);
        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvarsOuter));
        var Is = MkIs(f, ClassTyCon(ad, types));

        var bvarsInner = new List<Bpl.Variable>();
        var h = BplBoundVar("h", Predef.HeapType, bvarsInner);
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvarsInner));
        var goodHeap = FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h);
        var isBoxes = BplAnd(Map(Enumerable.Range(0, arity), i => MkIs(boxes[i], types[i], true)));
        var pre = FunctionCall(tok, Requires(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var applied = FunctionCall(tok, Apply(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var applied_is = MkIs(applied, types[ad.Arity], true);

        sink.AddTopLevelDeclaration(new Axiom(tok,
          BplForall(bvarsOuter, BplTrigger(Is),
            BplIff(Is,
              BplForall(bvarsInner, BplTrigger(applied),
                BplImp(BplAnd(BplAnd(goodHeap, isBoxes), pre), applied_is))))));
      }
      /*
         axiom (forall f: HandleType, t0: Ty, t1: Ty, u0: Ty, u1: Ty ::
           { $Is(f, Tclass._System.___hFunc1(t0, t1)), $Is(f, Tclass._System.___hFunc1(u0, u1)) }
           $Is(f, Tclass._System.___hFunc1(t0, t1)) &&
           (forall bx: Box :: { $IsBox(bx, u0), $IsBox(bx, t0) }
               $IsBox(bx, u0) ==> $IsBox(bx, t0)) &&  // contravariant arguments
           (forall bx: Box :: { $IsBox(bx, t1), $IsBox(bx, u1) }
               $IsBox(bx, t1) ==> $IsBox(bx, u1))     // covariant result
           ==>
           $Is(f, Tclass._System.___hFunc1(u0, u1)));
      */
      {
        var bvarsOuter = new List<Bpl.Variable>();
        var f = BplBoundVar("f", Predef.HandleType, bvarsOuter);
        var typesT = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvarsOuter));
        var IsT = MkIs(f, ClassTyCon(ad, typesT));
        var typesU = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("u" + i, Predef.Ty, bvarsOuter));
        var IsU = MkIs(f, ClassTyCon(ad, typesU));

        Func<Expr, Expr, Expr> Inner = (a, b) => {
          var bvarsInner = new List<Bpl.Variable>();
          var bx = BplBoundVar("bx", Predef.BoxType, bvarsInner);
          var isBoxA = MkIs(bx, a, true);
          var isBoxB = MkIs(bx, b, true);
          var tr = new Bpl.Trigger(tok, true, new[] { isBoxA }, new Bpl.Trigger(tok, true, new[] { isBoxB }));
          var imp = BplImp(isBoxA, isBoxB);
          return BplForall(bvarsInner, tr, imp);
        };

        var body = IsT;
        for (int i = 0; i < arity; i++) {
          body = BplAnd(body, Inner(typesU[i], typesT[i]));
        }
        body = BplAnd(body, Inner(typesT[arity], typesU[arity]));
        body = BplImp(body, IsU);
        sink.AddTopLevelDeclaration(new Axiom(tok,
          BplForall(bvarsOuter, new Bpl.Trigger(tok, true, new[] { IsT, IsU }), body)));
      }
      /*  This is the allocatedness consequence axiom of arrow types for their reads sets:
        axiom (forall f: HandleType, t0: Ty, t1: Ty, h: Heap ::
          { $IsAlloc(f, Tclass._System.___hFunc1(t0, t1), h) }
          $IsGoodHeap(h)
          ==>
          (
            $IsAlloc(f, Tclass._System.___hFunc1(t0, t1), h)
              ==>
              (forall bx0: Box ::
                { Apply1(t0, t1, f, h, bx0) } { Reads1(t0, t1, f, h, bx0) }
                $IsBox(bx0, t0) && $IsAllocBox(bx0, t0, h)
                && precondition of f(bx0) holds in h
                ==>
                  (everything in reads set of f(bx0) is allocated in h)
          ));
        It is an implication, not a definition.  A function value is allocated when what it captures is
        allocated, and its reads set does not show all it captures: () => n reads nothing and returns n.
        The converse made such a value allocated in a heap where n is not, and so proved false, also
        through the monotonicity of $IsAlloc along $HeapSucc (erniecohen/dafny#132).
      */
      {
        var bvarsOuter = new List<Bpl.Variable>();
        var f = BplBoundVar("f", Predef.HandleType, bvarsOuter);
        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvarsOuter));
        var h = BplBoundVar("h", Predef.HeapType, bvarsOuter);
        var goodHeap = FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h);
        var isAlloc = MkIsAlloc(f, ClassTyCon(ad, types), h);

        var bvarsInner = new List<Bpl.Variable>();
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvarsInner));
        var isAllocBoxes = BplAnd(Map(Enumerable.Range(0, arity), i =>
          BplAnd(MkIs(boxes[i], types[i], true), MkIsAlloc(boxes[i], types[i], h, true))));
        var pre = FunctionCall(tok, Requires(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var applied = FunctionCall(tok, Apply(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));

        // (forall r: ref :: {Reads1(t0, t1, f, h, bx0)[$Box(r)]}  r != null && Reads1(t0, t1, f, h, bx0)[$Box(r)] ==> h[r, alloc])
        var bvarsR = new List<Bpl.Variable>();
        var r = BplBoundVar("r", Predef.RefType, bvarsR);
        var rNonNull = Bpl.Expr.Neq(r, Predef.Null);
        var reads = FunctionCall(tok, Reads(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var rInReads = IsSetMember(tok, reads, FunctionCall(tok, BuiltinFunction.Box, null, r), true);
        var rAlloc = IsAlloced(tok, h, r);
        var isAllocReads = BplForall(bvarsR, BplTrigger(rInReads), BplImp(BplAnd(rNonNull, rInReads), rAlloc));

        sink.AddTopLevelDeclaration(new Axiom(tok,
          BplForall(bvarsOuter, BplTrigger(isAlloc),
            BplImp(goodHeap,
              BplImp(isAlloc,
                BplForall(bvarsInner,
                  new Bpl.Trigger(tok, true, new List<Bpl.Expr> { applied }, BplTrigger(reads)),
                  BplImp(BplAnd(isAllocBoxes, pre), isAllocReads)))))));
      }
      /*  This is the allocatedness consequence axiom of arrow types:
        axiom (forall f: HandleType, t0: Ty, t1: Ty, h: Heap ::
          { $IsAlloc(f, Tclass._System.___hFunc1(t0, t1), h) }
          $IsGoodHeap(h) &&
          $IsAlloc(f, Tclass._System.___hFunc1(t0, t1), h)
          ==>
              (forall bx0: Box ::
                { Apply1(t0, t1, f, h, bx0) }
                $IsAllocBox(bx0, t0, h)
                && precondition of f(bx0) holds in h
                ==>
                  $IsAllocBox(Apply1(t0, t1, f, h, bx0), t1, h))
          ));
      */
      {
        var bvarsOuter = new List<Bpl.Variable>();
        var f = BplBoundVar("f", Predef.HandleType, bvarsOuter);
        var types = Map(Enumerable.Range(0, arity + 1), i => BplBoundVar("t" + i, Predef.Ty, bvarsOuter));
        var h = BplBoundVar("h", Predef.HeapType, bvarsOuter);
        var goodHeap = FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, h);
        var isAlloc = MkIsAlloc(f, ClassTyCon(ad, types), h);

        var bvarsInner = new List<Bpl.Variable>();
        var boxes = Map(Enumerable.Range(0, arity), i => BplBoundVar("bx" + i, Predef.BoxType, bvarsInner));
        var isAllocBoxes = BplAnd(Map(Enumerable.Range(0, arity), i => MkIsAlloc(boxes[i], types[i], h, true)));
        var pre = FunctionCall(tok, Requires(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var applied = FunctionCall(tok, Apply(ad.Arity), Predef.BoxType, Concat(types, Cons(h, Cons<Bpl.Expr>(f, boxes))));
        var applied_isAlloc = MkIsAlloc(applied, types[ad.Arity], h, true);

        sink.AddTopLevelDeclaration(new Axiom(tok,
          BplForall(bvarsOuter, BplTrigger(isAlloc),
            BplImp(BplAnd(goodHeap, isAlloc),
              BplForall(bvarsInner, BplTrigger(applied),
                BplImp(BplAnd(isAllocBoxes, pre), applied_isAlloc))))));
      }
    }
  }

  private string AddTyAxioms(TopLevelDecl td) {
    Contract.Requires(td != null);
    IOrigin tok = td.Origin;

    // use the internal type synonym, if any
    if (!RevealedInScope(td) && td is RevealableTypeDecl revealableTypeDecl) {
      td = revealableTypeDecl.SelfSynonymDecl();
    }
    Contract.Assume(td is SubsetTypeDecl or not TypeSynonymDecl); // this is expected of the caller

    var func = GetOrCreateTypeConstructor(td);
    var name = func.Name;

    // Produce uniqueness or injectivity axioms, unless the type is one that may (non-uniquely) stand for another type.
    if (td is not AbstractTypeDecl and not InternalTypeSynonymDecl) {
      var tagAxiom = CreateTagAndCallingForTypeConstructor(td);
      AddOtherDefinition(func, tagAxiom);

      // Create the injectivity axiom and its function
      /*
         function List_0(Ty) : Ty;
         axiom (forall t0: Ty :: { List(t0) } List_0(List(t0)) == t0);
      */
      for (int i = 0; i < func.InParams.Count; i++) {
        var args = MkTyParamBinders(td.TypeArgs, out var argExprs);
        var inner = FunctionCall(tok, name, Predef.Ty, argExprs);
        Bpl.Variable tyVarIn = BplFormalVar(null, Predef.Ty, true);
        Bpl.Variable tyVarOut = BplFormalVar(null, Predef.Ty, false);
        var injname = name + "_" + i;
        var injfunc = new Bpl.Function(tok, injname, Singleton(tyVarIn), tyVarOut);
        sink.AddTopLevelDeclaration(injfunc);
        var outer = FunctionCall(tok, injname, args[i].TypedIdent.Type, inner);
        Bpl.Expr qq = BplForall(args, BplTrigger(inner), Bpl.Expr.Eq(outer, argExprs[i]));
        var injectivityAxiom = new Axiom(tok, qq, name + " injectivity " + i);
        AddOtherDefinition(injfunc, injectivityAxiom);
      }
    }

    // Boxing axiom (important for the properties of unbox)
    /*
       axiom (forall T: Ty, bx: Box ::
         { $IsBox(bx, List(T)) }
         $IsBox(bx, List(T))
            ==> $Box($Unbox(bx): DatatypeType) == bx
             && $Is($Unbox(bx): DatatypeType, List(T)));
    */
    // For a type whose boxes carry a newtype, see AddNewtypeBoxAxiom.
    var tdType = UserDefinedType.FromTopLevelDecl(td.Origin, td);
    if (!ModeledAsBoxType(tdType) && !CarriesNewtypeTag(tdType)) {
      var args = MkTyParamBinders(td.TypeArgs, out var argExprs);
      var ty_repr = TrType(tdType);
      var typeTerm = FunctionCall(tok, name, Predef.Ty, argExprs);
      AddBoxUnboxAxiom(tok, name, typeTerm, ty_repr, args);
    }

    return name;
  }

  /* Create the Tag and calling Tag on this type constructor
   *
   * The common case:
   *     const unique TagList: TyTag;
   *     const unique tytagFamily$List: TyTagFamily;  // defined once for each type named "List"
   *     axiom (forall t0: Ty :: { List(t0) } Tag(List(t0)) == TagList && TagFamily(List(t0)) == tytagFamily$List);
   * For types obtained via an abstract import, just do:
   *     const unique tytagFamily$List: TyTagFamily;  // defined once for each type named "List"
   *     axiom (forall t0: Ty :: { List(t0) } TagFamily(List(t0)) == tytagFamily$List);
   */
  private Axiom CreateTagAndCallingForTypeConstructor(TopLevelDecl td) {
    IOrigin tok = td.Origin;
    var inner_name = GetClass(td).TypedIdent.Name;
    string name = "T" + inner_name;

    var args = MkTyParamBinders(td.TypeArgs, out var argExprs);
    var inner = FunctionCall(tok, name, Predef.Ty, argExprs);
    Bpl.Expr body = Bpl.Expr.True;

    if (!td.EnclosingModuleDefinition.IsFacade) {
      var tagName = "Tag" + inner_name;
      var tag = new Bpl.Constant(tok, new Bpl.TypedIdent(tok, tagName, Predef.TyTag), true);
      sink.AddTopLevelDeclaration(tag);
      body = Bpl.Expr.Eq(FunctionCall(tok, "Tag", Predef.TyTag, inner), new Bpl.IdentifierExpr(tok, tag));
    }

    if (!tytagConstants.TryGetValue(td.Name, out var tagFamily)) {
      tagFamily = new Bpl.Constant(Token.NoToken,
        new Bpl.TypedIdent(Token.NoToken, "tytagFamily$" + td.Name, Predef.TyTagFamily), true);
      tytagConstants.Add(td.Name, tagFamily);
    }

    body = BplAnd(body,
      Bpl.Expr.Eq(FunctionCall(tok, "TagFamily", Predef.TyTagFamily, inner), new Bpl.IdentifierExpr(tok, tagFamily)));

    var qq = BplForall(args, BplTrigger(inner), body);
    var tagAxiom = new Axiom(tok, qq, name + " Tag");
    return tagAxiom;
  }

  private void AddBitvectorTypeAxioms(int w) {
    Contract.Requires(0 <= w);

    if (w == 0) {
      // the axioms for bv0 are already in DafnyPrelude.bpl
      return;
    }

    // box/unbox axiom
    var tok = Token.NoToken;
    var printableName = "bv" + w;
    var dafnyType = new BitvectorType(options, w);
    var boogieType = BplBvType(w);
    var typeTerm = TypeToTy(dafnyType);
    AddBoxUnboxAxiom(tok, printableName, typeTerm, boogieType, []);

    // axiom (forall v: bv3 :: { $Is(v, TBitvector(3)) } $Is(v, TBitvector(3)));
    var vVar = BplBoundVar("v", boogieType, out var v);
    var bvs = new List<Variable>() { vVar };
    var isBv = MkIs(v, typeTerm);
    var tr = BplTrigger(isBv);
    sink.AddTopLevelDeclaration(new Bpl.Axiom(tok, new Bpl.ForallExpr(tok, bvs, tr, isBv)));

    // axiom (forall v: bv3, heap: Heap :: { $IsAlloc(v, TBitvector(3), h) } $IsAlloc(v, TBitvector(3), heap));
    vVar = BplBoundVar("v", boogieType, out v);
    var heapVar = BplBoundVar("heap", Predef.HeapType, out var heap);
    bvs = [vVar, heapVar];
    var isAllocBv = MkIsAlloc(v, typeTerm, heap);
    tr = BplTrigger(isAllocBv);
    sink.AddTopLevelDeclaration(new Bpl.Axiom(tok, new Bpl.ForallExpr(tok, bvs, tr, isAllocBv)));
  }

  /// <summary>
  /// Generate:
  ///     axiom (forall args: Ty, bx: Box ::
  ///       { $IsBox(bx, name(argExprs)) }
  ///       $IsBox(bx, name(argExprs)) ==>
  ///         $Box($Unbox(bx): tyRepr) == bx &&
  ///         $Is($Unbox(bx): tyRepr, name(argExprs)));
  /// </summary>
  private void AddBoxUnboxAxiom(IOrigin tok, string printableName, Bpl.Expr typeTerm, Bpl.Type tyRepr, List<Variable> args) {
    Contract.Requires(tok != null);
    Contract.Requires(printableName != null);
    Contract.Requires(typeTerm != null);
    Contract.Requires(tyRepr != null);
    Contract.Requires(args != null);

    var bxVar = BplBoundVar("bx", Predef.BoxType, out var bx);
    var unbox = FunctionCall(tok, BuiltinFunction.Unbox, tyRepr, bx);
    var box_is = MkIs(bx, typeTerm, true);
    var unbox_is = MkIs(unbox, typeTerm, false);
    var box_unbox = FunctionCall(tok, BuiltinFunction.Box, null, unbox);
    sink.AddTopLevelDeclaration(
      new Axiom(tok,
        BplForall(Snoc(args, bxVar), BplTrigger(box_is),
          BplImp(box_is, BplAnd(Bpl.Expr.Eq(box_unbox, bx), unbox_is))),
        "Box/unbox axiom for " + printableName));
  }

  /// <summary>
  /// See GeneratePartialGuesses for an example of how GenerateAndCheckGuesses emits.
  /// </summary>
  private void GenerateAndCheckGuesses(IOrigin tok, List<BoundVar> bvars, List<BoundedPool> bounds, Expression expr,
    Attributes triggerAttributes, bool autoTriggerSearchFailed, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
    Contract.Requires(tok != null);
    Contract.Requires(bvars != null);
    Contract.Requires(bounds != null);
    Contract.Requires(expr != null);
    Contract.Requires(builder != null);
    Contract.Requires(etran != null);

    List<(List<(BoundVar, Expression)>, Expression)> partialGuesses = GeneratePartialGuesses(bvars, expr);
    var disjuncts = new List<Bpl.Expr>();
    foreach (var tup in partialGuesses) {
      var body = etran.TrExpr(tup.Item2);
      Bpl.Expr typeConstraints = Bpl.Expr.True;
      var undetermined = new List<BoundVar>();
      var substMap = new Dictionary<IVariable, Expression>();
      foreach (var be in tup.Item1) {
        if (be.Item2 == null) {
          undetermined.Add(be.Item1);
        } else {
          substMap.Add(be.Item1, be.Item2);
          var guess = etran.TrExpr(be.Item2);
          typeConstraints = BplAnd(typeConstraints, be.Item2 is BoxingCastExpr cast
            ? BoxOfValueIs(etran.TrExpr(cast.E), cast.FromType, guess, be.Item1.Type)
            : MkIs(guess, be.Item1.Type));
          if (etran.RestrictsOldDomains && be.Item1.Type.MayShowReferences) {
            // The body of the expression is checked for a witness that is allocated in the previous state
            typeConstraints = BplAnd(typeConstraints, MkIsAlloc(guess, be.Item1.Type, etran.HeapExpr));
          }
        }
      }
      var canCalls = etran.CanCallAssumption(tup.Item2);
      body = BplImp(canCalls, body);
      body = BplAnd(typeConstraints, body);

      if (undetermined.Count != 0) {
        List<bool> freeOfAlloc;
        if (etran.RestrictsOldDomains) {
          freeOfAlloc = undetermined.ConvertAll(bv => !bv.Type.MayShowReferences);
        } else {
          freeOfAlloc = BoundedPool.HasBounds(bounds, BoundedPool.PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc);
          if (!options.Get(CommonOptionBag.LegacySuchThatAllocation)) {
            // The list has an entry for each of "bvars", not only for the undetermined ones
            var freeOfAllocByVariable = freeOfAlloc;
            freeOfAlloc = undetermined.ConvertAll(bv => freeOfAllocByVariable[bvars.IndexOf(bv)]);
          }
        }
        var bvs = new List<Variable>();
        var typeAntecedent = etran.TrBoundVariables(undetermined, bvs, false, freeOfAlloc);
        var triggers = TrTrigger(etran, triggerAttributes, tok, substMap, undetermined);
        body = new Bpl.ExistsExpr(tok, bvs, triggers, BplAnd(typeAntecedent, body));
      }
      disjuncts.Add(body);
    }
    Bpl.Expr w;
    if (disjuncts.Count <= MaxChainedGuesses) {
      w = Bpl.Expr.False;
      foreach (var d in disjuncts) {
        w = BplOr(d, w);
      }
    } else {
      disjuncts.Reverse();
      w = BalancedOr(disjuncts, 0, disjuncts.Count);
    }
    builder.Add(Assert(tok, w, new LetSuchThatExists(bvars, expr, autoTriggerSearchFailed), builder.Context));
  }

  /// <summary>
  /// The disjunction of disjuncts[lo..hi), in that order, nested to a depth logarithmic in its length.
  /// </summary>
  private static Bpl.Expr BalancedOr(List<Bpl.Expr> disjuncts, int lo, int hi) {
    if (hi - lo == 1) {
      return disjuncts[lo];
    }
    var mid = lo + (hi - lo) / 2;
    return BplOr(BalancedOr(disjuncts, lo, mid), BalancedOr(disjuncts, mid, hi));
  }

  /// <summary>
  /// GenerateAndCheckGuesses chains at most this many disjuncts, as it always has, and balances a longer disjunction.
  /// A chain is as deep as it is long, and on macOS Boogie's recursive passes overflow the stack of the thread that
  /// runs them on a chain of about 1,000 disjuncts.
  /// </summary>
  private const int MaxChainedGuesses = 729;

  /// <summary>
  /// GeneratePartialGuesses returns at most about this many partial guesses.
  /// </summary>
  private const int MaxPartialGuesses = 20000;

  /// <summary>
  /// Take a linear scan through the bound variables, for each one considering specific guesses.
  /// Then, fill in "expression" with those guesses, remembering which variables have been substituted for what.
  /// What's returned is a list of tuples of the form (substitutionMappings, expressionWithSubstitutions).
  ///
  /// In substitutionMappings, a mapping "x := null" says for the caller to quantify over "x".
  /// Any non-null mappings, say "x := e0, y := e1" say that "x" and "y" have been replaced by "e0" and "e1" in "expression"
  /// to form "expressionWithSubstitutions".
  /// 
  /// The reason for returning substitutionMappings rather than just a list of variables is so that the caller can
  /// apply these substitutions in triggers that were computed for the entire "expression". Therefore, each non-null
  /// mapping "x := e" is one where "e" is acceptable in a trigger. 
  ///
  /// Here is an example. Assuming that the types of a,b,c are nonempty and that we obtain
  ///
  ///   GuessWitnesses(c):  0, a, b
  ///   GuessWitnesses(b):  10
  ///   GuessWitnesses(a):  88
  ///  
  /// then GeneratePartialGuesses works as follows:
  ///
  ///   GeneratePartialGuesses([a, b, c], X || Y(a) || Z(a, c)) {
  ///     yield ([], X) // since X does not mention a or b or c
  /// 
  ///     GeneratePartialGuesses([b, c], Y(a) || Z(a, c)) {
  ///       yield ([], Y(a)) // since Y(a) does not mention b or c
  /// 
  ///       GeneratePartialGuesses([c], Z(a, c)) {
  ///         GeneratePartialGuesses([], Z(a, c)) {
  ///           yield ([], Z(a, c)) // no vars
  ///         }
  /// 
  ///         yield ([c:=null], Z(a, c)) // quantify over c
  ///         yield ([c:=0], Z(a, 0)) // guess c := 0
  ///         yield ([c:=a], Z(a, a)) // guess c := a
  ///         yield ([c:=b], Z(a, b)) // guess c := b
  ///       }
  ///
  ///       yield ([c:=null], Z(a, c)) // since b does not occur in expression
  ///       yield ([c:=0], Z(a, 0)) // since b does not occur in expression
  ///       yield ([c:=a], Z(a, a)) // since b does not occur in expression
  ///       yield ([b:=null, c:=b], Z(a, b)) // quantify over b
  ///       yield ([b:=10, c:=10], Z(a, 10)) // guess b := 10
  ///     }
  ///
  ///     yield ([a:=null], Y(a)) // quantify over a
  ///     yield ([a:=88], Y(88)) // guess a := 88
  ///  
  ///     yield ([a:=null, c:=null], Z(a, c)) // quantify over a
  ///     yield ([a:=88, c:=null], Z(88, c)) // guess a := 88
  ///
  ///     yield ([a:=null, c:=0], Z(a, 0)) // quantify over a
  ///     yield ([a:=88, c:=0], Z(88, 0)) // guess a := 88
  ///
  ///     yield ([a:=null, c:=a], Z(a, a)) // quantify over a
  ///     yield ([a:=88, c:=88], Z(88, 88)) // guess a := 88
  ///
  ///     yield ([a:=null, b:=null, c:=b], Z(a, b)) // quantify over a
  ///     yield ([a:=88, b:=null, c:=b], Z(88, b)) // guess a := 88
  ///
  ///     yield ([a:=null, b:=10, c:=10], Z(a, 10)) // quantify over a
  ///     yield ([a:=88, b:=10, c:=10], Z(88, 10)) // guess a := 88
  ///   }
  ///
  /// From these yields, the caller (GenerateAndCheckGuesses) will then emit the following disjuncts:
  /// 
  ///   XCallCall ==> X
  /// 
  ///   exists a :: Is(a, A) && (YCanCall(a) ==> Y(a))
  ///   YCanCall(88) ==> Y(88)
  /// 
  ///   exists a, c :: Is(a, A) && Is(c, C) && (ZCanCall(a, b) ==> Z(a, c))
  ///   exists c :: Is(c, C) && (ZCanCall(88, c) ==> Z(88, c))
  /// 
  ///   exists a :: Is(a, A) && (ZCanCall(a, 0) ==> Z(a, 0))
  ///   ZCanCall(88, 0) ==> Z(88, 0)
  ///
  ///   exists a :: Is(a, A) && (ZCanCall(a, a) ==> Z(a, a))
  ///   ZCanCall(88, 88) ==> Z(88, 88)
  ///
  ///   exists a, b :: Is(a, A) && Is(b, B) && (ZCanCall(a, b) ==> Z(a, b))
  ///   exists b :: Is(b, B) && (ZCanCall ==> Z(88, b))
  ///
  ///   exists a :: Is(a, A) && (ZCanCall(a, 10) ==> Z(a, 10))
  ///   ZCanCall(88, 10) ==> Z(88, 10)
  ///
  /// Without a bound, the number of tuples is the product, over the variables, of one plus the number of guesses
  /// for the variable, which is exponential in the number of variables, and GenerateAndCheckGuesses asserts a
  /// disjunction with one disjunct for each tuple.  So at most MaxPartialGuesses tuples are kept, those that
  /// quantify over the fewest variables (PartialGuessesToKeep).  The guesses are only hints: the tuple that
  /// quantifies over every variable is always kept, and each of the others implies it.  A call that returns at most
  /// MaxPartialGuesses tuples without the bound returns the same tuples, in the same order, with it.
  /// </summary>
  List<(List<(BoundVar, Expression)>, Expression)> GeneratePartialGuesses(List<BoundVar> bvars, Expression expression) {
    if (bvars.Count == 0) {
      var tup = (new List<(BoundVar, Expression)>(), expression);
      return [tup];
    }

    var result = new List<(List<(BoundVar, Expression)>, Expression)>();

    var (exprIndependentOfVars, exprMentionsVars) = SeparateDisjunctsAccordingToVariableUsage(bvars, expression);
    if (!LiteralExpr.IsFalse(exprIndependentOfVars)) {
      var tup = (new List<(BoundVar, Expression)>(), exprIndependentOfVars);
      result.Add(tup);
      expression = exprMentionsVars;
    }

    var x = bvars[0];
    var otherBvars = bvars.GetRange(1, bvars.Count - 1);
    var partialGuesses = GeneratePartialGuesses(otherBvars, expression);
    // in the special case that x does not even occur in a partial guess (and we know the type has a value for x), we
    // can just ignore x (null below); otherwise, one possible result is to quantify over x, and the others guess a value for x
    var guesses = partialGuesses.Select(tup =>
      !FreeVariablesUtil.ContainsFreeVariable(tup.Item2, false, x) && x.Type.KnownToHaveToAValue(x.IsGhost)
        ? null : GuessWitnesses(x, tup.Item2).ToList()).ToList();
    var keep = PartialGuessesToKeep(partialGuesses, guesses, MaxPartialGuesses - result.Count);
    for (var i = 0; i < partialGuesses.Count; i++) {
      var tup = partialGuesses[i];
      if (guesses[i] == null) {
        if (keep(i, -1)) {
          result.Add(tup);
        }
        continue;
      }

      // one possible result is to quantify over x
      if (keep(i, -1)) {
        var vs = new List<(BoundVar, Expression)>() { (x, null) };
        vs.AddRange(tup.Item1);
        result.Add((vs, tup.Item2));
      }

      // other possibilities involve guessing a value for x
      for (var j = 0; j < guesses[i].Count; j++) {
        if (!keep(i, j)) {
          continue;
        }
        var guess = AsValueOfType(guesses[i][j], x.Type);
        var g = Substitute(tup.Item2, x, guess);
        List<(BoundVar, Expression)> vs = [(x, guess)];
        AddRangeSubst(vs, tup.Item1, x, guess);
        result.Add((vs, g));
      }
    }
    return result;
  }

  /// <summary>
  /// Decides which of the tuples that GeneratePartialGuesses builds for a variable x from the partial guesses for the
  /// remaining variables to keep: keep(i, -1) for the one that quantifies over x (or ignores it, when guesses[i] is
  /// null), and keep(i, j) for the one that guesses guesses[i][j].  If there are at most "budget" of them, all are kept.
  /// Otherwise the tuples that quantify over no variable are kept, among them the one that quantifies over every
  /// variable that it does not ignore, and the rest of the budget goes to the tuples that quantify over the fewest
  /// variables, in order.  keep must be called once for each tuple, in the order in which they are built.
  /// </summary>
  private static Func<int, int, bool> PartialGuessesToKeep(List<(List<(BoundVar, Expression)>, Expression)> partialGuesses,
    List<List<Expression>> guesses, int budget) {
    var total = partialGuesses.Count + guesses.Sum(g => g?.Count ?? 0);
    if (total <= budget) {
      return (_, _) => true;
    }

    int Quantified(int i) => partialGuesses[i].Item1.Count(be => be.Item2 == null);
    bool GuessesNothing(int i) => partialGuesses[i].Item1.TrueForAll(be => be.Item2 == null);
    int Score(int i, int j) => Quantified(i) + (j < 0 && guesses[i] != null ? 1 : 0);

    var room = budget;
    var countByScore = new SortedDictionary<int, int>();
    for (var i = 0; i < partialGuesses.Count; i++) {
      if (GuessesNothing(i)) {
        room--;
      } else {
        countByScore[Score(i, -1)] = countByScore.GetValueOrDefault(Score(i, -1)) + 1;
      }
      if (guesses[i] != null && guesses[i].Count != 0) {
        countByScore[Score(i, 0)] = countByScore.GetValueOrDefault(Score(i, 0)) + guesses[i].Count;
      }
    }
    // keep every tuple whose score is below threshold, and the first "extra" ones whose score is threshold
    var threshold = int.MaxValue;
    var extra = 0;
    foreach (var (score, count) in countByScore) {
      if (count > room) {
        threshold = score;
        extra = room;
        break;
      }
      room -= count;
    }
    return (i, j) => {
      if (j < 0 && GuessesNothing(i)) {
        return true;
      }
      var score = Score(i, j);
      if (score < threshold) {
        return true;
      } else if (score == threshold && 0 < extra) {
        extra--;
        return true;
      }
      return false;
    };
  }

  /// <summary>
  /// Return a pair of expressions (a, b) such that the disjunction "a || b" is equivalent to "expression"
  /// and expression "a" does not mention any variable in "vars".
  /// Expression "a" is always returned as "false" unless the types of all variables in "vars" are known to have a value.
  /// </summary>
  (Expression, Expression) SeparateDisjunctsAccordingToVariableUsage(List<BoundVar> vars, Expression expression) {
    Expression a = Expression.CreateBoolLiteral(expression.Origin, false);

    if (vars.Any(x => !x.Type.KnownToHaveToAValue(x.IsGhost))) {
      return (a, expression);
    }

    // Place the left-most var-independent disjuncts into "a" and the rest into "b". 
    // The loop below has the effect of:
    //         var d: List<Expression> := Expression.Disjuncts(expression);
    //         var (prefix, rest) :|
    //             "prefix" is the longest prefix of "d" where no Expression mentions a variable in "vars" and
    //             "rest" is the remaining Expression's of "d";
    //         return (Or(prefix), Or(rest));
    // But the loop optimizes the case where "prefix" is empty, returning "(false, expression)" in the event
    // that the first element of "d" contains some variable in "vars".
    Expression b = Expression.CreateBoolLiteral(expression.Origin, false);
    var seenDisjunctsWithoutVariables = false;
    var seenDisjunctsWithVariables = false;
    foreach (var disjunct in Expression.Disjuncts(expression)) {
      if (!seenDisjunctsWithVariables && !vars.Any(x => FreeVariablesUtil.ContainsFreeVariable(disjunct, false, x))) {
        a = Expression.CreateOr(a, disjunct);
        seenDisjunctsWithoutVariables = true;
      } else if (!seenDisjunctsWithoutVariables) {
        // everything goes into the second component, so no need to split up into new disjunction
        return (a, expression);
      } else {
        b = Expression.CreateOr(b, disjunct);
        seenDisjunctsWithVariables = true;
      }
    }

    return (a, b);
  }

  /// <summary>
  /// "e", with the representation of a value of type "type". Its membership in "type" is not checked.
  /// </summary>
  private Expression AsValueOfType(Expression e, Type type) {
    if (HaveSameRepresentation(e.Type, type)) {
      return e;
    }
    return ModeledAsBoxType(type)
      ? new BoxingCastExpr(e, e.Type, type) { Type = type }
      : new UnboxingCastExpr(e, e.Type, type) { Type = type };
  }

  private void AddRangeSubst(List<(BoundVar, Expression)> vs, List<(BoundVar, Expression)> aa, IVariable v, Expression e) {
    Contract.Requires(vs != null);
    Contract.Requires(aa != null);
    Contract.Requires(v != null);
    Contract.Requires(e != null);
    foreach (var be in aa) {
      if (be.Item2 == null) {
        vs.Add(be);
      } else {
        vs.Add((be.Item1, Substitute(be.Item2, v, e)));
      }
    }
  }

  IEnumerable<Expression> GuessWitnesses(BoundVar x, Expression expr) {
    Contract.Requires(x != null);
    Contract.Requires(expr != null);
    var xType = x.Type.NormalizeExpand();
    if (xType is BoolType) {
      var lit = Expression.CreateBoolLiteral(x.Origin, false);
      yield return lit;
      lit = Expression.CreateBoolLiteral(x.Origin, true);
      yield return lit;
      yield break;  // there are no more possible witnesses for booleans
    } else if (xType is CharType) {
      // TODO: something could be done for character literals
    } else if (xType.IsDatatype) {
      var dt = xType.AsDatatype;
      Expression zero = Zero(x.Origin, xType);
      if (zero != null) {
        yield return zero;
      }

      foreach (var ctor in dt.Ctors) {
        if (ctor.Formals.Count == 0) {
          var v = new DatatypeValue(x.Origin, dt.Name, ctor.Name, new List<Expression>()) {
            Ctor = ctor,
            InferredTypeArgs = xType.TypeArgs,
            Type = xType
          };
          yield return v;
        }
      }
    } else if (Zero(x.Origin, xType) is { } zero) {
      yield return zero;
    }

    var bounds = ModuleResolver.DiscoverAllBounds_SingleVar(x, expr, out _);
    foreach (var bound in bounds) {
      if (bound is IntBoundedPool intBoundedPool) {
        if (intBoundedPool.LowerBound != null) {
          yield return intBoundedPool.LowerBound;
        }
        if (intBoundedPool.UpperBound != null) {
          yield return Expression.CreateDecrement(intBoundedPool.UpperBound, 1);
        }

      } else if (bound is SubSetBoundedPool subSetBoundedPool) {
        yield return subSetBoundedPool.UpperBound;

      } else if (bound is SuperSetBoundedPool superSetBoundedPool) {
        yield return superSetBoundedPool.LowerBound;

      } else if (bound is SetBoundedPool setBoundedPool) {
        if (setBoundedPool.Set.Resolved is DisplayExpression display) {
          foreach (var el in display.Elements) {
            yield return el;
          }
        }

      } else if (bound is MultiSetBoundedPool multiSetBoundedPool) {
        if (multiSetBoundedPool.MultiSet.Resolved is DisplayExpression display) {
          foreach (var el in display.Elements) {
            yield return el;
          }
        }

      } else if (bound is SeqBoundedPool seqBoundedPool) {
        if (seqBoundedPool.Seq.Resolved is DisplayExpression display) {
          foreach (var el in display.Elements) {
            yield return el;
          }
        }

      } else if (bound is MapBoundedPool mapBoundedPool) {
        if (mapBoundedPool.Map.Resolved is MapDisplayExpr display) {
          foreach (var maplet in display.Elements) {
            yield return maplet.A;
          }
        }

      } else if (bound is ExactBoundedPool exactBoundedPool) {
        yield return exactBoundedPool.E;
      }
    }
  }

  /// <summary>
  /// Return a zero-equivalent value for "typ", or return null (for any reason whatsoever).
  /// </summary>
  Expression Zero(IOrigin tok, Type typ) {
    Contract.Requires(tok != null);
    Contract.Requires(typ != null);
    typ = typ.NormalizeToAncestorType();
    if (typ is BoolType) {
      return Expression.CreateBoolLiteral(tok, false);
    } else if (typ is CharType) {
      return new CharLiteralExpr(tok, CharType.DefaultValue.ToString()) { Type = Type.Char };
    } else if (typ.IsNumericBased(Type.NumericPersuasion.Int)) {
      return Expression.CreateIntLiteral(tok, 0);
    } else if (typ.IsNumericBased(Type.NumericPersuasion.Real)) {
      return Expression.CreateRealLiteral(tok, BaseTypes.BigDec.ZERO);
    } else if (typ.IsBigOrdinalType) {
      return Expression.CreateNatLiteral(tok, 0, Type.BigOrdinal);
    } else if (typ.IsBitVectorType) {
      return new LiteralExpr(tok, 0) { Type = typ };
    } else if (typ.IsRefType) {
      return new LiteralExpr(tok) { Type = typ };  // null
    } else if (typ.IsDatatype) {
      return null;  // this can be improved
    } else if (typ is SetType setType) {
      return new SetDisplayExpr(tok, setType.Finite, []) { Type = typ };
    } else if (typ is MultiSetType) {
      return new MultiSetDisplayExpr(tok, []) { Type = typ };
    } else if (typ is SeqType) {
      return new SeqDisplayExpr(tok, []) { Type = typ };
    } else if (typ is MapType mapType) {
      return new MapDisplayExpr(tok, mapType.Finite, []) { Type = typ };
    } else if (typ is ArrowType) {
      // TODO: do better than just returning null
      return null;
    } else if (typ.IsAbstractType || typ.IsInternalTypeSynonym) {
      return null;
    } else if (typ.IsTraitType) {
      Contract.Assert(options.Get(CommonOptionBag.GeneralTraits) != CommonOptionBag.GeneralTraitsOptions.Legacy);
      return null;
    } else if (typ.IsTypeParameter) {
      return null;
    } else {
      Contract.Assume(false);  // unexpected type
      return null;
    }
  }

  void AddRevealableTypeDecl(RevealableTypeDecl d) {
    Contract.Requires(d != null);
    if (RevealedInScope(d)) {
      if (d is NewtypeDecl) {
        var dd = (NewtypeDecl)d;
        AddTypeDecl(dd);
        AddClassMembers(dd, true, true);
        if (dd.InvariantTypeDecl != null) {
          // Issue 105: the type that the newtype's name denotes, "raw N" restricted by the invariants
          AddTypeDecl(dd.InvariantTypeDecl);
        }
      } else if (d is DefaultClassDecl defaultClassDecl) {
        AddClassMembers(defaultClassDecl, options.OptimizeResolution < 1, true);
      } else if (d is ClassLikeDecl) {
        var cl = (ClassLikeDecl)d;
        AddClassMembers(cl, options.OptimizeResolution < 1, true);
        if (cl.NonNullTypeDecl != null) {
          AddTypeDecl(cl.NonNullTypeDecl);
        }
        AddClassInvariantTypeDecls(cl);
        if (d is IteratorDecl) {
          AddIteratorSpecAndBody((IteratorDecl)d);
        }
      } else if (d is DatatypeDecl) {
        var dd = (DatatypeDecl)d;
        AddDatatype(dd);
        AddClassMembers(dd, true, true);
        if (dd.InvariantTypeDecl != null) {
          // Issue 105: the type that the datatype's name denotes, the raw type restricted by the invariants
          AddTypeDecl(dd.InvariantTypeDecl);
        }
      } else if (d is SubsetTypeDecl) {
        AddTypeDecl((SubsetTypeDecl)d);
      } else if (d is TypeSynonymDecl) {
        //do nothing, this type will be transparent to translation
      } else {
        Contract.Assert(false);
      }
    } else {
      // Create a type constructor for the export-provided type. But note:
      //   -- A DefaultClassDecl does not need a type constructor.
      //   -- Reference types give rise to two type declarations, the nullable version and the non-null version.
      //      For a type that is only export-provided, the type that is exported is an abstract-type version
      //      of the non-null type. Thus, for a class declaration and reference-type trait declaration, we
      //      do not create a type constructor.
      if (d is not DefaultClassDecl && d is not ClassLikeDecl { IsReferenceTypeDecl: true }) {
        GetOrCreateTypeConstructor(d.SelfSynonymDecl());
      }

      if (d is TopLevelDeclWithMembers topLevelDeclWithMembers) {
        AddClassMembers(topLevelDeclWithMembers, true, false);
      }
    }
  }

  void AddTypeDecl(NewtypeDecl dd) {
    Contract.Requires(dd != null);
    Contract.Ensures(fuelContext == Contract.OldValue(fuelContext));

    FuelContext oldFuelContext = this.fuelContext;
    this.fuelContext = FuelSetting.NewFuelContext(dd);

    // Issue 105: where the header has moved into the InvariantTypeDecl (see NewtypeDecl.TakeHeaderClauses), "raw N"
    // is the base type with no constraint, as inhabited as the base type, and ghost, so it has nothing to check. The
    // header's constraint and witness are checked as those of the InvariantTypeDecl (see AddTypeDecl(SubsetTypeDecl)).
    // A member witness is likewise checked as a const of the invariant type, including membership in the base
    // type. In that case raw N needs no separate default-zero check, even when there were no header clauses.
    if (dd.MovedHeaderClauses == null &&
        !(dd.InvariantTypeDecl != null && dd.Members.Exists(member => member is MemberWitness))) {
      AddWellformednessCheck(dd);
    }

    // Add $Is and $IsAlloc axioms for the newtype
    currentModule = dd.EnclosingModuleDefinition;
    AddRedirectingTypeDeclAxioms(false, dd, dd.FullName);
    AddRedirectingTypeDeclAxioms(true, dd, dd.FullName);
    currentModule = null;

    this.fuelContext = oldFuelContext;
  }

  /// <summary>
  /// Issue 105: for a class with member invariants, the types "C?", the raw class restricted by the invariants, and
  /// "raw C", the non-null raw class.
  /// </summary>
  void AddClassInvariantTypeDecls(ClassLikeDecl cl) {
    if (cl.InvariantTypeDecl != null) {
      AddTypeDecl(cl.InvariantTypeDecl);
    }
    if (cl.RawNonNullTypeDecl != null) {
      AddTypeDecl(cl.RawNonNullTypeDecl);
    }
  }

  void AddTypeDecl(SubsetTypeDecl dd) {
    Contract.Requires(dd != null);
    Contract.Ensures(fuelContext == Contract.OldValue(fuelContext));

    FuelContext oldFuelContext = this.fuelContext;
    this.fuelContext = FuelSetting.NewFuelContext(dd);

    // Issue 105: the well-formedness of the type of a declaration with member invariants is that of its invariants,
    // which are checked as predicates, and of its witness, which is checked as a const of the type. A newtype whose
    // header has moved into the type (see NewtypeDecl.TakeHeaderClauses) is checked here instead, for the header's
    // constraint and witness, the default witness included, against every conjunct.
    if (!Attributes.Contains(dd.Attributes, "axiom") &&
        dd is not InvariantTypeDecl || dd is InvariantTypeDecl { Owner: NewtypeDecl { MovedHeaderClauses: not null } }) {
      AddWellformednessCheck(dd);
    }
    currentModule = dd.EnclosingModuleDefinition;
    // Add $Is and $IsAlloc axioms for the subset type
    AddRedirectingTypeDeclAxioms(false, dd, dd.FullName);
    AddRedirectingTypeDeclAxioms(true, dd, dd.FullName);
    currentModule = null;
    this.fuelContext = oldFuelContext;
  }

  /// <summary>
  /// Generate $Is (if "!generateIsAlloc") or $IsAlloc (if "generateIsAlloc") axioms for the newtype/subset-type "dd",
  /// whose printable name is "fullName".
  /// 
  /// Given that the type "dd" is
  ///
  ///     (new)type dd<X> = x: Base<Y> | constraint
  ///
  /// the $Is axioms have the form
  ///
  ///     axiom (forall o: dd ::
  ///         { $Is(o, Tclass.dd) }
  ///         $Is(o, Tclass.dd) ==>
  ///             $Is(o, Tclass.Base) && constraintCanCall && constraint);
  ///     axiom (forall o: dd ::
  ///         { $Is(o, Tclass.dd) }
  ///         $Is(o, Tclass.Base) && (constraintCanCall ==> constraint) ==>
  ///             $Is(o, Tclass.dd));
  /// 
  /// and the $IsAlloc axiom has the form
  ///
  ///     axiom (forall o: dd, $h: Heap ::
  ///         { $IsAlloc(o, Tclass.dd, $h) }
  ///         $IsAlloc(o, Tclass.dd, $h) <==> $IsAlloc(o, Tclass.Base, $h));
  /// </summary>
  void AddRedirectingTypeDeclAxioms<T>(bool generateIsAlloc, T dd, string fullName)
    where T : TopLevelDecl, RedirectingTypeDecl {
    Contract.Requires(dd != null);
    Contract.Requires((dd.Var != null && dd.Constraint != null) || dd is NewtypeDecl);
    Contract.Requires(fullName != null);

    var vars = MkTyParamBinders(dd.TypeArgs, out var typeArgs);
    var typeTerm = ClassTyCon(dd, typeArgs);

    var baseType = dd.Var != null ? dd.Var.Type : ((NewtypeDecl)(object)dd).BaseType;
    var oBplType = TrType(baseType);
    var c = new BoundVar(dd.Origin, CurrentIdGenerator.FreshId("c"), baseType);
    var o = BplBoundVar((dd.Var ?? c).AssignUniqueName((dd.IdGenerator)), oBplType, vars);

    // The predicates are stated on "o" itself, or on its box if the box is known to need a tag (see NewtypeTraitBoxes)
    var subject = o;
    var subjectIsBox = ModeledAsBoxType(baseType);
    if (IsNominalNewtype(dd) || CarriesNewtypeTag(baseType)) {
      subject = BoxIfNecessary(dd.Origin, o, baseType);
      subjectIsBox = true;
      if (IsNominalNewtype(dd)) {
        subject = MkNewtypeBox(dd.Origin, typeTerm, subject);
      }
    }

    if (generateIsAlloc) {
      var h = BplBoundVar("$h", Predef.HeapType, vars);
      // $IsAlloc(o, ..)
      var isAlloc = MkIsAlloc(subject, typeTerm, h, subjectIsBox);
      Bpl.Expr body;
      var trigger = BplTrigger(isAlloc);
      if (baseType.IsNumericBased() || baseType.IsBitVectorType || baseType.IsBoolType || baseType.IsCharType) {
        body = isAlloc;
      } else {
        Bpl.Expr rhs = MkIsAlloc(o, baseType, h);
        if (dd is NonNullTypeDecl) {
          trigger.Next = BplTrigger(rhs);
        }
        body = BplIff(isAlloc, rhs);
      }

      var comment = $"$IsAlloc axiom for {dd.WhatKind} {fullName}";
      var axiom = new Bpl.Axiom(dd.Tok, BplForall(vars, BplTrigger(isAlloc), body), comment);
      AddOtherDefinition(GetOrCreateTypeConstructor(dd), axiom);

    } else {
      // $Is(o, ..)
      var isPredicate = MkIs(subject, typeTerm, subjectIsBox);
      var trigger = BplTrigger(isPredicate);
      var etran = new ExpressionTranslator(this, Predef, NewOneHeapExpr(dd.Origin), null);
      Bpl.Expr parentConstraint;
      Expression condition;
      if (baseType.IsNumericBased() || baseType.IsBitVectorType || baseType.IsBoolType ||
          (baseType.IsCharType && options.Get(CommonOptionBag.LegacyUnguardedChar))) {
        // optimize this to only use the numeric/bitvector constraint, not the whole $Is thing on the base type
        parentConstraint = Bpl.Expr.True;
        var udt = UserDefinedType.FromTopLevelDecl(dd.Origin, dd);
        var idExpr = Expression.CreateIdentExpr(dd.Var ?? c);
        condition = ModuleResolver.GetImpliedTypeConstraint(idExpr, udt);
      } else {
        parentConstraint = MkIs(o, baseType);
        if (dd is NonNullTypeDecl) {
          trigger.Next = BplTrigger(parentConstraint);
        }
        condition = dd.Constraint ?? Expression.CreateBoolLiteral(dd.Origin, true);
      }
      if (dd is InvariantTypeDecl invariantTypeDecl) {
        var box = subjectIsBox ? subject : BoxIfNecessary(dd.Origin, o, baseType);
        AddFinishedValueAxioms(invariantTypeDecl, vars, o, box, isPredicate);
        if (RequiresFinishedValue(dd)) {
          parentConstraint = BplAnd(parentConstraint, OfFinishedType(dd.Origin, box, typeTerm));
        }
      }

      var constraintCanCall = etran.CanCallAssumption(condition);
      if (ArrowType.IsPartialArrowTypeName(dd.Name)) {
        // Hack for now. TODO: The resolver currently sets up the constraint of a partial arrow as being
        // a total arrow such that "forall bx: Box :: f(bx) == {}". However, it ought to be
        // "forall bx: Box :: f.requires(bx) ==> f(bx) == {}". When that gets fixed, the hack here is no longer needed.
        constraintCanCall = Bpl.Expr.True;
      }
      var canCallIsJustTrue = constraintCanCall == Bpl.Expr.True;
      var constraint = etran.TrExpr(condition);
      var comment = $"$Is axiom{(canCallIsJustTrue ? "" : "s")} for {dd.WhatKind} {fullName}";

      var rhs = BplAnd(parentConstraint, BplAnd(constraintCanCall, constraint));
      var body = canCallIsJustTrue ? BplIff(isPredicate, rhs) : BplImp(isPredicate, rhs);
      var axiom = new Bpl.Axiom(dd.Origin, BplForall(vars, trigger, body), comment);
      AddOtherDefinition(GetOrCreateTypeConstructor(dd), axiom);

      if (!canCallIsJustTrue) {
        body = BplImp(BplAnd(parentConstraint, BplImp(constraintCanCall, constraint)), isPredicate);
        axiom = new Bpl.Axiom(dd.Origin, BplForall(vars, BplTrigger(isPredicate), body), null);
        AddOtherDefinition(GetOrCreateTypeConstructor(dd), axiom);
      }
    }
  }


  /// <summary>
  /// Ancestors already computed by ConvertExpression during this translation, keyed by the type object and the
  /// visibility scope it was normalized in. Well-formedness re-translates the operand of every conversion, so
  /// a nested cast "((b as L0) as L1) ... as LN" over a chain of newtypes asks for the ancestors of the same
  /// O(N) type objects O(N^2) times, and each uncached walk follows up to N layers (issue 378).
  /// </summary>
  private readonly Dictionary<(Type Type, VisibilityScope Scope), Type> ancestorTypeCache =
    new(new AncestorTypeCacheKeyComparer());

  private sealed class AncestorTypeCacheKeyComparer : IEqualityComparer<(Type Type, VisibilityScope Scope)> {
    public bool Equals((Type Type, VisibilityScope Scope) x, (Type Type, VisibilityScope Scope) y) {
      return ReferenceEquals(x.Type, y.Type) && ReferenceEquals(x.Scope, y.Scope);
    }

    public int GetHashCode((Type Type, VisibilityScope Scope) key) {
      return HashCode.Combine(RuntimeHelpers.GetHashCode(key.Type), RuntimeHelpers.GetHashCode(key.Scope));
    }
  }

  /// <summary>
  /// Same result as type.NormalizeToAncestorType(). Translation runs after resolution, so a type object and
  /// the declarations it reaches no longer change, and the walk depends only on them and on the current
  /// visibility scope. Only Resolved results are cached; Undetermined and Cyclic ones are recomputed each time,
  /// so a cycle still throws, and a type that still mentions an unresolved proxy is never cached.
  /// </summary>
  private Type CachedAncestorType(Type type) {
    var key = (type, Type.GetScope());
    if (ancestorTypeCache.TryGetValue(key, out var cached)) {
      return cached;
    }
    var ancestry = type.NormalizeToAncestorTypeChecked();
    if (ancestry.Kind == Type.AncestorTypeKind.Resolved) {
      ancestorTypeCache[key] = ancestry.AncestorType;
      return ancestry.AncestorType;
    }
    return type.NormalizeToAncestorType();
  }

  /// <summary>
  /// Returns the translation of converting "r", whose Dafny type was "fromType", to a value of type "toType".
  /// The translation assumes that "r" is known to be a value of type "toType".
  /// </summary>
  Bpl.Expr ConvertExpression(IOrigin tok, Bpl.Expr r, Type fromType, Type toType) {
    Contract.Requires(tok != null);
    Contract.Requires(r != null);
    Contract.Requires(fromType != null);
    Contract.Requires(toType != null);
    if ((CarriesNewtypeTag(fromType) || CarriesNewtypeTag(toType)) && (ModeledAsBoxType(fromType) || ModeledAsBoxType(toType))) {
      // The ancestor types do not show the newtypes
      return ConvertNewtypeBox(r.tok, r, fromType, toType);
    }
    toType = CachedAncestorType(toType);
    fromType = CachedAncestorType(fromType);
    if (fromType.IsTypeParameter) {
      return UnboxUnlessInherentlyBoxed(r, toType);
    } else if (toType.IsTraitType && !toType.IsRefType && !fromType.IsTraitType && !fromType.IsRefType) {
      // cast to a non-reference trait, from a datatype or from a newtype that extends it (which the ancestor of
      // "fromType", its base type, no longer shows)
      return BoxIfNecessary(r.tok, r, fromType);
    } else if (fromType.IsNumericBased(Type.NumericPersuasion.Int)) {
      if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
        // do nothing
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
        r = FunctionCall(tok, BuiltinFunction.IntToReal, null, r);
      } else if (toType.IsCharType) {
        r = FunctionCall(tok, BuiltinFunction.CharFromInt, null, r);
      } else if (toType.IsBitVectorType) {
        r = IntToBV(tok, r, toType);
      } else if (toType.IsBigOrdinalType) {
        r = FunctionCall(tok, "ORD#FromNat", Predef.BigOrdinalType, r);
      } else {
        Contract.Assert(false, $"No translation implemented from {fromType} to {toType}");
      }
      return r;
    } else if (fromType.IsBitVectorType) {
      var fromWidth = fromType.AsBitVectorType.Width;
      if (toType.IsBitVectorType) {
        // conversion from one bitvector type to another
        var toWidth = toType.AsBitVectorType.Width;
        if (fromWidth == toWidth) {
          // no conversion
        } else if (fromWidth < toWidth) {
          var zeros = BplBvLiteralExpr(tok, BaseTypes.BigNum.ZERO, toWidth - fromWidth);
          if (fromWidth == 0) {
            r = zeros;
          } else {
            var concat = new Bpl.BvConcatExpr(tok, zeros, r);
            // There's a bug in Boogie that causes a warning to be emitted if a BvConcatExpr is passed as the argument
            // to $Box, which takes a type argument.  The bug can apparently be worked around by giving an explicit
            // (and other redudant) type conversion.
            r = Bpl.Expr.CoerceType(tok, concat, BplBvType(toWidth));
          }
        } else if (toWidth == 0) {
          r = BplBvLiteralExpr(tok, BaseTypes.BigNum.ZERO, toWidth);
        } else {
          r = new Bpl.BvExtractExpr(tok, r, toWidth, 0);
        }
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
        r = FunctionCall(tok, "nat_from_bv" + fromWidth, Bpl.Type.Int, r);
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
        r = FunctionCall(tok, "nat_from_bv" + fromWidth, Bpl.Type.Int, r);
        r = FunctionCall(tok, BuiltinFunction.IntToReal, null, r);
      } else if (toType.IsCharType) {
        r = FunctionCall(tok, "nat_from_bv" + fromWidth, Bpl.Type.Int, r);
        r = FunctionCall(tok, BuiltinFunction.CharFromInt, null, r);
      } else if (toType.IsBigOrdinalType) {
        r = FunctionCall(tok, "nat_from_bv" + fromWidth, Bpl.Type.Int, r);
        r = FunctionCall(tok, "ORD#FromNat", Predef.BigOrdinalType, r);
      } else {
        Contract.Assert(false, $"No translation implemented from {fromType} to {toType}");
      }
      return r;
    } else if (fromType.IsCharType) {
      if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
        r = FunctionCall(tok, BuiltinFunction.CharToInt, null, r);
      } else if (toType.IsCharType) {
        // do nothing
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
        r = FunctionCall(tok, BuiltinFunction.CharToInt, null, r);
        r = FunctionCall(tok, BuiltinFunction.IntToReal, null, r);
      } else if (toType.IsBitVectorType) {
        r = FunctionCall(tok, BuiltinFunction.CharToInt, null, r);
        r = IntToBV(tok, r, toType);
      } else if (toType.IsBigOrdinalType) {
        r = FunctionCall(tok, BuiltinFunction.CharToInt, null, r);
        r = FunctionCall(tok, "ORD#FromNat", Bpl.Type.Int, r);
      } else {
        Contract.Assert(false, $"No translation implemented from {fromType} to {toType}");
      }
      return r;
    } else if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
      if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
        // do nothing
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
        r = FunctionCall(tok, BuiltinFunction.RealToInt, null, r);
      } else if (toType.IsBitVectorType) {
        r = FunctionCall(tok, BuiltinFunction.RealToInt, null, r);
        r = IntToBV(tok, r, toType);
      } else if (toType.IsCharType) {
        r = FunctionCall(tok, BuiltinFunction.RealToInt, null, r);
        r = FunctionCall(tok, BuiltinFunction.CharFromInt, null, r);
      } else if (toType.IsBigOrdinalType) {
        r = FunctionCall(tok, BuiltinFunction.RealToInt, null, r);
        r = FunctionCall(tok, "ORD#FromNat", Bpl.Type.Int, r);
      } else {
        Contract.Assert(false, $"No translation implemented from {fromType} to {toType}");
      }
      return r;
      // "r" now denotes an integer
    } else if (fromType.IsBigOrdinalType) {
      if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
        r = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, r);
      } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
        r = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, r);
        r = FunctionCall(tok, BuiltinFunction.IntToReal, null, r);
      } else if (toType.IsCharType) {
        r = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, r);
        r = FunctionCall(tok, BuiltinFunction.CharFromInt, null, r);
      } else if (toType.IsBitVectorType) {
        r = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, r);
        r = IntToBV(tok, r, toType);
      } else if (toType.IsBigOrdinalType) {
        // do nothing
      } else {
        Contract.Assert(false, $"No translation implemented from {fromType} to {toType}");
      }
      return r;
    } else if (fromType.IsRefType && toType.IsRefType) {
      return r;
    } else if (!fromType.IsTraitType && !toType.IsTraitType &&
               (fromType.IsRefType || toType.IsRefType || (fromType.IsDatatype && toType.IsDatatype && !Type.SameHead(fromType, toType)))) {
      // A cast from a non-reference trait whose operand is the "this" of the trait, where the contract or the body of a
      // member of the trait is used for a class or datatype that extends the trait. So "r" is not a trait value, but the
      // value it was made from. See https://github.com/erniecohen/dafny/issues/1036.
      return UnboxUnlessInherentlyBoxed(BoxIfNecessary(r.tok, r, fromType), toType);
    } else if (fromType.IsRefType) {
      return BoxIfNecessary(r.tok, r, fromType);
    } else if (toType.IsRefType) {
      return UnboxUnlessInherentlyBoxed(r, toType);
    } else if (toType.IsTraitType) {
      // cast to a non-reference trait
      return BoxIfNecessary(r.tok, r, fromType);
    } else if (fromType.IsTraitType) {
      // cast from a non-reference trait
      return UnboxUnlessInherentlyBoxed(r, toType);
    } else if (fromType.IsSubtypeOf(toType, false, false, options.Get(CommonOptionBag.LegacyTypeArgumentChecks))) {
      return AdaptBoxing(r.tok, r, fromType, toType);
    } else {
      // In all other legal cases, the representations of "fromType" and "toType" are the same.
      // The following assertion shows which cases we expect.
      Contract.Assert(
        Type.SameHead(fromType, toType) ||
        fromType.AsNewtype != null ||
        toType.AsNewtype != null
      );
      return r;
    }
  }

  private Bpl.Expr IntToBV(IOrigin tok, Bpl.Expr r, Type toType) {
    var toWidth = toType.AsBitVectorType.Width;
    if (RemoveLit(r) is Bpl.LiteralExpr) {
      Bpl.LiteralExpr e = (Bpl.LiteralExpr)RemoveLit(r);
      if (e.isBigNum) {
        var toBound = BaseTypes.BigNum.FromBigInt(BigInteger.One << toWidth);  // 1 << toWidth
        if (e.asBigNum <= toBound) {
          return BplBvLiteralExpr(r.tok, e.asBigNum, toType.AsBitVectorType);
        }
      }
    }
    return FunctionCall(tok, "nat_to_bv" + toWidth, BplBvType(toWidth), r);
  }

  /// <summary>
  /// Emit checks that "expr" (which may or may not be a value of type "expr.Type"!) is a value of type "toType".
  /// </summary>
  void CheckResultToBeInType(IOrigin tok, Expression expr, Type toType, Variables locals, BoogieStmtListBuilder builder, ExpressionTranslator etran, string errorMsgPrefix = "", Type establishedArrowBase = null) {
    Contract.Requires(tok != null);
    Contract.Requires(expr != null);
    Contract.Requires(toType != null);
    Contract.Requires(builder != null);
    Contract.Requires(etran != null);
    Contract.Requires(errorMsgPrefix != null);

    var toTypeFamily = toType.NormalizeToAncestorType();
    var fromType = expr.Type;
    var fromTypeFamily = expr.Type.NormalizeToAncestorType();

    // Lazily create a local variable "o" to hold the value of the from-expression
    Bpl.IdentifierExpr o = null;
    void PutSourceIntoLocal() {
      if (o == null) {
        var oType = fromTypeFamily.IsCharType ? Type.Int : fromType;
        var oVar = locals.GetOrAdd(new Bpl.LocalVariable(tok, new Bpl.TypedIdent(tok, CurrentIdGenerator.FreshId("newtype$check#"), TrType(oType))));
        o = new Bpl.IdentifierExpr(tok, oVar);
        var rhs = etran.TrExpr(expr);
        if (fromTypeFamily.IsCharType) {
          rhs = FunctionCall(expr.Origin, "char#ToInt", Bpl.Type.Int, rhs);
        }
        builder.Add(Bpl.Cmd.SimpleAssign(tok, o, rhs));
      }
    }

    Contract.Assert(options.Get(CommonOptionBag.GeneralTraits) != CommonOptionBag.GeneralTraitsOptions.Legacy ||
                    fromType.IsRefType == toType.IsRefType ||
                    (fromType.IsTypeParameter && toType.IsTraitType));
    if (toType.IsRefType || fromType.IsTraitType || toType.IsArrowType) {
      PutSourceIntoLocal();
      CheckSubrange(tok, o, fromType, toType, expr, builder, errorMsgPrefix, etran: etran);
      return;
    }

    if (fromType.IsNumericBased(Type.NumericPersuasion.Real) && !toType.IsNumericBased(Type.NumericPersuasion.Real)) {
      // this operation is well-formed only if the real-based number represents an integer
      //   assert Real(Int(o)) == o;
      PutSourceIntoLocal();
      Bpl.Expr from = FunctionCall(tok, BuiltinFunction.RealToInt, null, o);
      Bpl.Expr e = FunctionCall(tok, BuiltinFunction.IntToReal, null, from);
      e = Bpl.Expr.Binary(tok, Bpl.BinaryOperator.Opcode.Eq, e, o);
      builder.Add(Assert(tok, e, new IsInteger(expr, errorMsgPrefix), builder.Context));
    }

    if (options.Get(CommonOptionBag.ExtendedNewtypeBases)
          ? fromTypeFamily.IsBigOrdinalType && !toTypeFamily.IsBigOrdinalType
          : fromType.IsBigOrdinalType && !toType.IsBigOrdinalType) {
      PutSourceIntoLocal();
      Bpl.Expr boundsCheck = FunctionCall(tok, "ORD#IsNat", Bpl.Type.Bool, o);
      builder.Add(Assert(tok, boundsCheck, new ConversionIsNatural(errorMsgPrefix, expr), builder.Context));
    }

    if (toTypeFamily.IsBitVectorType) {
      var toWidth = toTypeFamily.AsBitVectorType.Width;
      var toBound = BaseTypes.BigNum.FromBigInt(BigInteger.One << toWidth);  // 1 << toWidth
      Bpl.Expr boundsCheck = null;
      var dafnyBound = new BinaryExpr(expr.Origin, BinaryExpr.Opcode.LeftShift, Expression.CreateIntLiteral(expr.Origin, 1), Expression.CreateIntLiteral(expr.Origin, toWidth));
      Expression dafnyBoundsCheck = null;
      if (fromTypeFamily.IsBitVectorType) {
        var fromWidth = fromTypeFamily.AsBitVectorType.Width;
        if (toWidth < fromWidth) {
          // Check "expr < (1 << toWidth)" in type "fromType" (note that "1 << toWidth" is indeed a value in "fromType")
          PutSourceIntoLocal();
          var bound = BplBvLiteralExpr(tok, toBound, fromTypeFamily.AsBitVectorType);
          boundsCheck = FunctionCall(expr.Origin, "lt_bv" + fromWidth, Bpl.Type.Bool, o, bound);
          dafnyBoundsCheck = new BinaryExpr(expr.Origin, BinaryExpr.Opcode.And,
            new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Le, new LiteralExpr(expr.Origin, 0), expr),
            new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Lt, expr, dafnyBound)
        );
        }
      } else if (fromType.IsNumericBased(Type.NumericPersuasion.Int) || fromTypeFamily.IsCharType) {
        // Check "expr < (1 << toWidth)" in type "int"
        PutSourceIntoLocal();
        var bound = Bpl.Expr.Literal(toBound);
        boundsCheck = BplAnd(Bpl.Expr.Le(Bpl.Expr.Literal(0), o), Bpl.Expr.Lt(o, bound));
        dafnyBoundsCheck = Expression.CreateAnd(
          Expression.CreateLess(Expression.CreateIntLiteral(expr.Origin, 0), expr),
          Expression.CreateAtMost(expr, dafnyBound));
      } else if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
        // Check "Int(expr) < (1 << toWidth)" in type "int"
        PutSourceIntoLocal();
        var bound = Bpl.Expr.Literal(toBound);
        var oi = FunctionCall(tok, BuiltinFunction.RealToInt, null, o);
        boundsCheck = BplAnd(Bpl.Expr.Le(Bpl.Expr.Literal(0), oi), Bpl.Expr.Lt(oi, bound));
        var intExpr = new ExprDotName(expr.Origin, expr, new Name("Floor"), null);
        dafnyBoundsCheck = new BinaryExpr(expr.Origin, BinaryExpr.Opcode.And,
          new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Le, new LiteralExpr(expr.Origin, 0), intExpr),
          new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Lt, intExpr, dafnyBound)
        );
      } else if (fromType.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) && fromTypeFamily.IsBigOrdinalType) {
        var bound = Bpl.Expr.Literal(toBound);
        var oi = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, o);
        boundsCheck = Bpl.Expr.Lt(oi, bound);
        var intExpr = new ExprDotName(expr.Origin, expr, new Name("Offset"), null);
        dafnyBoundsCheck = new BinaryExpr(expr.Origin, BinaryExpr.Opcode.And,
          new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Le, new LiteralExpr(expr.Origin, 0), intExpr),
          new BinaryExpr(expr.Origin, BinaryExpr.Opcode.Lt, intExpr, dafnyBound)
        );
      }

      if (boundsCheck != null) {
        builder.Add(Assert(tok, boundsCheck, new ConversionFit("value", toType, dafnyBoundsCheck, errorMsgPrefix), builder.Context));
      }

    } else if (toTypeFamily.IsCharType) {
      if (fromType.IsNumericBased(Type.NumericPersuasion.Int)) {
        PutSourceIntoLocal();
        var boundsCheck = FunctionCall(Token.NoToken, BuiltinFunction.IsChar, null, o);
        var dafnyBoundsCheck = Utils.MakeCharBoundsCheck(options, expr);
        builder.Add(Assert(tok, boundsCheck, new ConversionFit("value", toType, dafnyBoundsCheck, errorMsgPrefix), builder.Context));
      } else if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
        PutSourceIntoLocal();
        var oi = FunctionCall(tok, BuiltinFunction.RealToInt, null, o);
        var boundsCheck = FunctionCall(Token.NoToken, BuiltinFunction.IsChar, null, oi);
        Expression intExpr = new ExprDotName(expr.Origin, expr, new Name("Floor"), null);
        var dafnyBoundsCheck = Utils.MakeCharBoundsCheck(options, intExpr);
        builder.Add(Assert(tok, boundsCheck, new ConversionFit("real value", toType, dafnyBoundsCheck, errorMsgPrefix), builder.Context));
      } else if (fromTypeFamily.IsBitVectorType) {
        var fromWidth = fromTypeFamily.AsBitVectorType.Width;
        // Every value in a smaller carrier is already a character. Unicode
        // mode also excludes surrogates, first reachable at width 16.
        if (fromWidth > (options.Get(CommonOptionBag.UnicodeCharacters) ? 15 : 16)) {
          PutSourceIntoLocal();
          var intValue = FunctionCall(tok, "nat_from_bv" + fromWidth, Bpl.Type.Int, o);
          var boundsCheck = FunctionCall(tok, BuiltinFunction.IsChar, null, intValue);
          Expression intExpr = new ConversionExpr(expr.Origin, expr, Type.Int);
          var dafnyBoundsCheck = Utils.MakeCharBoundsCheck(options, intExpr);
          builder.Add(Assert(tok, boundsCheck, new ConversionFit("bit-vector value", toType, dafnyBoundsCheck, errorMsgPrefix), builder.Context));
        }
      } else if (fromType.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) && fromTypeFamily.IsBigOrdinalType) {
        PutSourceIntoLocal();
        var oi = FunctionCall(tok, "ORD#Offset", Bpl.Type.Int, o);
        var boundsCheck = FunctionCall(tok, BuiltinFunction.IsChar, null, oi);
        var offset = new ExprDotName(expr.Origin, expr, new Name("Offset"), null);
        var dafnyBoundsCheck = Utils.MakeCharBoundsCheck(options, offset);
        builder.Add(Assert(tok, boundsCheck, new ConversionFit("ORDINAL value", toType, dafnyBoundsCheck, errorMsgPrefix), builder.Context));
      }

    } else if (toType.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) && toTypeFamily.IsBigOrdinalType) {
      if (fromType.IsNumericBased(Type.NumericPersuasion.Int)) {
        PutSourceIntoLocal();
        Bpl.Expr boundsCheck = Bpl.Expr.Le(Bpl.Expr.Literal(0), o);
        var desc = new ConversionPositive("integer", toType, expr, errorMsgPrefix);
        builder.Add(Assert(tok, boundsCheck, desc, builder.Context));
      }
      if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
        PutSourceIntoLocal();
        var oi = FunctionCall(tok, BuiltinFunction.RealToInt, null, o);
        Bpl.Expr boundsCheck = Bpl.Expr.Le(Bpl.Expr.Literal(0), oi);
        var intExpr = new ExprDotName(expr.Origin, expr, new Name("Floor"), null);
        var desc = new ConversionPositive("real", toType, intExpr, errorMsgPrefix);
        builder.Add(Assert(tok, boundsCheck, desc, builder.Context));
      }

    } else if (toType.IsNumericBased(Type.NumericPersuasion.Int)) {
      // already checked that BigOrdinal or real inputs are integral
    } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
      // already checked that BigOrdinal is integral
    }

    if (!options.Get(CommonOptionBag.LegacyTypeArgumentChecks) &&
        toTypeFamily.TypeArgs.Count != 0 && !Type.IsSupertype(toTypeFamily, fromTypeFamily)) {
      // The type arguments may be constrained, as in "[-1] as seq<nat>" (issue 811)
      PutSourceIntoLocal();
      CheckSubrange(tok, o, fromType, toTypeFamily, expr, builder, errorMsgPrefix, etran: etran);
    }

    if (toType.NormalizeExpandKeepConstraints().AsRedirectingType != null) {
      PutSourceIntoLocal();
      Bpl.Expr be;
      if (fromType.IsNumericBased() || fromTypeFamily.IsBitVectorType) {
        be = ConvertExpression(expr.Origin, o, fromType, toType);
      } else if (fromTypeFamily.IsCharType) {
        be = ConvertExpression(expr.Origin, o, Dafny.Type.Int, toType);
      } else if (options.Get(CommonOptionBag.ExtendedNewtypeBases) && fromTypeFamily.IsBigOrdinalType) {
        // Preserve the entire ordinal for same-carrier casts, including limits.
        be = ConvertExpression(expr.Origin, o, fromTypeFamily, toTypeFamily);
      } else if (fromType.IsBigOrdinalType || options.Get(CommonOptionBag.ExtendedNewtypeBases) && fromTypeFamily.IsBigOrdinalType) {
        be = FunctionCall(expr.Origin, "ORD#Offset", Bpl.Type.Int, o);
        be = ConvertExpression(expr.Origin, be, Dafny.Type.Int, toType);
      } else {
        be = ConvertExpression(expr.Origin, o, fromType, toTypeFamily);
      }
      CheckResultToBeInType_Aux(tok, new BoogieWrapper(be, toTypeFamily), expr, toType.NormalizeExpandKeepConstraints(), builder, etran, errorMsgPrefix, establishedArrowBase);
    }
  }

  void CheckResultToBeInType_Aux(IOrigin tok, Expression boogieExpr, Expression origExpr, Type toType, BoogieStmtListBuilder builder, ExpressionTranslator etran, string errorMsgPrefix, Type establishedArrowBase = null) {
    Contract.Requires(tok != null);
    Contract.Requires(boogieExpr != null);
    Contract.Requires(origExpr != null);
    Contract.Requires(toType != null && toType.AsRedirectingType != null);
    Contract.Requires(builder != null);
    Contract.Requires(etran != null);
    Contract.Requires(errorMsgPrefix != null);
    if (options.Get(CommonOptionBag.ExtendedNewtypeBases) && establishedArrowBase != null &&
        toType is UserDefinedType { ResolvedClass: SubsetTypeDecl } &&
        toType.Equals(establishedArrowBase, true)) {
      // An already checked operand establishes this exact subset/family and
      // signature. Every enclosing destination newtype and differing subset
      // still checks its own predicate below. No membership fact is assumed.
      return;
    }
    // First, check constraints of base types
    var udt = (UserDefinedType)toType;
    var rdt = (RedirectingTypeDecl)udt.ResolvedClass;
    Type baseType;
    string kind;
    if (rdt is SubsetTypeDecl) {
      baseType = ((SubsetTypeDecl)rdt).RhsWithArgument(udt.TypeArgs);
      kind = "subset type";
    } else if (rdt is NewtypeDecl) {
      // Issue 105: with member invariants, the base type is instantiated, since the check of an invariant of a
      // generic type in it uses its type arguments. Issue 811: so does the check of a base type that is constrained,
      // like the base type T of Wrap<T>.
      baseType = !options.Get(CommonOptionBag.LegacyTypeArgumentChecks) || options.Get(CommonOptionBag.ConsistentObligationChecks) || options.Get(CommonOptionBag.ExtendedNewtypeBases) ||
                 options.Get(CommonOptionBag.MemberInvariants)
        ? ((NewtypeDecl)rdt).ConcreteBaseType(udt.TypeArgs)
        : ((NewtypeDecl)rdt).BaseType;
      kind = "newtype";
    } else {
      baseType = ((TypeSynonymDecl)rdt).RhsWithArgument(udt.TypeArgs);
      kind = "type synonym";
    }

    if (rdt is NewtypeDecl { InvariantTypeDecl: not null }) {
      // Issue 105: a base type that was inferred is a type proxy, which AsRedirectingType does not look through, so
      // the constraint of a newtype base would not be checked. Without member invariants, that is a separate issue.
      baseType = baseType.NormalizeExpandKeepConstraints();
    } else {
      // A newtype whose base type is inferred (newtype Y = x | P(x)) keeps the
      // resolver's type proxy as its BaseType, and AsRedirectingType does not look
      // through proxies. Without this step a conversion to Y checked only Y's own
      // constraint and skipped those of the inferred base, which then held as a
      // fact for every value of Y. Normalize strips proxies only, so an explicit
      // base, including a type synonym, is handled exactly as before.
      if (!options.Get(CommonOptionBag.LegacyInferredNewtypeBaseConversions)) {
        baseType = baseType.Normalize();
      }
      // A base type that is a type parameter was instantiated above, possibly with a type synonym (issue 811).
      if (!options.Get(CommonOptionBag.LegacyTypeArgumentChecks) && baseType is not TypeProxy) {
        baseType = baseType.NormalizeExpandKeepConstraints();
      }
    }
    if (baseType.AsRedirectingType != null) {
      CheckResultToBeInType_Aux(tok, boogieExpr, origExpr, baseType, builder, etran, errorMsgPrefix, establishedArrowBase);
    }
    if (rdt is InvariantTypeDecl invariantTypeDecl && !InvariantTypeDecl.IsReferenceType(invariantTypeDecl.Owner) &&
        RevealedInScope((RevealableTypeDecl)invariantTypeDecl)) {
      // Issue 105: the result of an operation of a newtype with member invariants, each invariant a separate obligation,
      // as at a conversion to the type. The value is one of "raw N<A>", which has the representation of the base type,
      // so that each invariant, applied to it, has the type arguments A.
      var typeMap = TypeParameter.SubstitutionMap(rdt.TypeArgs, udt.TypeArgs);
      var rawType = rdt.Var.Type.Subst(typeMap);
      var rawValue = new BoogieWrapper(CarriesNewtypeTag(rawType)
        ? ConvertExpression(tok, etran.TrExpr(boogieExpr), boogieExpr.Type, rawType)
        : etran.TrExpr(boogieExpr), rawType);
      var invariantConstraint = Substitute(rdt.Constraint, null, new() { { rdt.Var, rawValue } }, typeMap);
      CheckInvariantConjuncts(tok, invariantTypeDecl, invariantConstraint, toType, builder, etran, b => b, false, Bpl.Expr.True,
        errorMsgPrefix);
      return;
    }
    // Check any constraint defined in 'dd'
    if (rdt.Var != null) {
      // The opt-in path shares assertion-level splitting under the original guard.
      var typeMap = TypeParameter.SubstitutionMap(rdt.TypeArgs, udt.TypeArgs);
      Expression constraintValue = boogieExpr;
      if (options.Get(CommonOptionBag.ExtendedNewtypeBases) && boogieExpr is BoogieWrapper wrapper) {
        var formalType = rdt.Var.Type.Subst(typeMap);
        var valueView = NewtypeOperationView.Get(wrapper.Type, preserveSubsetTypes: true);
        var sourceView = NewtypeOperationView.Get(origExpr.Type, preserveSubsetTypes: true);
        var formalView = NewtypeOperationView.Get(formalType, preserveSubsetTypes: true);
        if (valueView.Status == NewtypeOperationView.ViewStatus.Resolved &&
            sourceView.Status == NewtypeOperationView.ViewStatus.Resolved &&
            formalView.Status == NewtypeOperationView.ViewStatus.Resolved &&
            valueView.BaseType.AsArrowType is { } valueArrow &&
            sourceView.BaseType.AsArrowType is { } sourceArrow &&
            formalView.BaseType.AsArrowType is { } formalArrow &&
            valueArrow.Equals(formalArrow, true) && sourceArrow.Equals(formalArrow, true)) {
          // Base constraints were checked above. Substitute at the predicate's
          // exact instantiated binder type, so arrow reads/requires/application
          // use the same heap convention as the declaration's predicate.
          // The existing handle is unchanged; no membership fact is assumed.
          constraintValue = new BoogieWrapper(wrapper.Expr, formalType);
        }
      }
      var variableType = rdt.Var.Type.Subst(typeMap);
      if (CarriesNewtypeTag(variableType)) {
        // "boogieExpr" has the ancestor type. The constraint may use the value as one of a trait of its newtype.
        constraintValue = new BoogieWrapper(ConvertExpression(tok, etran.TrExpr(boogieExpr), boogieExpr.Type, variableType), variableType);
      }
      var dafnyConstraint = Substitute(rdt.Constraint, null, new() { { rdt.Var, origExpr } }, typeMap);
      var boogieConstraint = Substitute(rdt.Constraint, null, new() { { rdt.Var, constraintValue } }, typeMap);

      var canCall = etran.CanCallAssumption(boogieConstraint);
      var description = new ConversionSatisfiesConstraints(errorMsgPrefix, kind, rdt.Name, dafnyConstraint);
      if (options.Get(CommonOptionBag.ConsistentObligationChecks)) {
        CheckPropositionUnderGuard(tok, boogieConstraint, canCall, description, builder, etran);
      } else {
        var constraint = etran.TrExpr(boogieConstraint);
        builder.Add(Assert(tok, BplImp(canCall, constraint), description, builder.Context));
      }
    }
  }


  /// <summary>
  /// The witness check sets the origin of its substituted constraint, and Substitute returns the
  /// constraint itself when the bound variable does not occur in it (as in "v: T | true"). Setting
  /// the origin of the declaration's own constraint would change the tokens of every later
  /// translation of that constraint in this process, in other modules too. Under
  /// --translation-workers it would race with those translations (issue 569), and under
  /// --persistent-translation a module's translation would depend on which other modules this
  /// process translated (issue 261). The shared constraint is cloned first, on every path.
  /// </summary>
  private static Expression Unshared(Expression substituted, Expression constraint) =>
    ReferenceEquals(substituted, constraint) ? new Cloner(false, true).CloneExpr(substituted) : substituted;

  void AddWellformednessCheck(RedirectingTypeDecl decl) {
    Contract.Requires(decl != null);
    Contract.Requires(sink != null && Predef != null);
    Contract.Requires(currentModule == null && codeContext == null && IsAllocContext == null);
    Contract.Ensures(currentModule == null && codeContext == null && IsAllocContext == null);

    proofDependencies.SetCurrentDefinition(MethodVerboseName(decl.FullDafnyName, MethodTranslationKind.SpecWellformedness), null);
    // Issue 105: the InvariantTypeDecl of a newtype whose header has moved into it is checked in place of the newtype
    // (see AddTypeDecl(NewtypeDecl)), under the newtype's attributes and as part of its verification, and a witness
    // member is checked as a const of the type.
    var invariantTypeDecl = decl as InvariantTypeDecl;
    var attributes = invariantTypeDecl != null ? invariantTypeDecl.Owner.Attributes : decl.Attributes;

    if (!InVerificationScope(decl) && !AddedInvariantsInVerificationScope((Declaration)decl)) {
      // Checked in other file
      return;
    }

    currentModule = decl.Module;
    codeContext = new CallableWrapper(decl, true);
    var etran = new ExpressionTranslator(this, Predef, decl.Tok, null);

    // parameters of the procedure
    var inParams = MkTyParamFormals(decl.TypeArgs, true);
    Type baseType;
    Bpl.Expr whereClause;
    if (decl.Var != null) {
      baseType = decl.Var.Type;
      Bpl.Type varType = TrType(baseType);
      whereClause = GetWhereClause(decl.Var.Origin, new Bpl.IdentifierExpr(decl.Var.Origin, decl.Var.AssignUniqueName(decl.IdGenerator), varType), baseType, etran, NOALLOC);
      // Do NOT use a where-clause in this declaration, because that would spoil the witness checking.
      inParams.Add(new Bpl.Formal(decl.Var.Origin, new Bpl.TypedIdent(decl.Var.Origin, decl.Var.AssignUniqueName(decl.IdGenerator), varType), true));
    } else {
      baseType = ((NewtypeDecl)decl).BaseType;
      whereClause = null;
    }

    // the procedure itself
    var req = new List<Bpl.Requires>();
    // modifies $Heap
    var mod = new List<Bpl.IdentifierExpr> {
        etran.HeapCastToIdentifierExpr,
      };
    var name = MethodName(decl, MethodTranslationKind.SpecWellformedness);
    var proc = new Bpl.Procedure(decl.Tok, name, [],
      inParams, [],
      false, req, mod, [], etran.TrAttributes(attributes, null));
    AddVerboseNameAttribute(proc, decl.FullDafnyName, MethodTranslationKind.SpecWellformedness);
    sink.AddTopLevelDeclaration(proc);

    // TODO: Can a checksum be inserted here?

    Contract.Assert(proc.InParams.Count == inParams.Count);
    // Changed the next line to strip from inParams instead of proc.InParams
    // They should be the same, but hence the added contract
    var implInParams = Bpl.Formal.StripWhereClauses(inParams);
    var locals = new Variables();
    var context = new BodyTranslationContext(false);
    var builder = new BoogieStmtListBuilder(this, options, context);
    builder.Add(new CommentCmd(string.Format("AddWellformednessCheck for {0} {1}", decl.WhatKind, decl)));
    builder.AddCaptureState(decl.Tok, false, "initial state");
    IsAllocContext = new IsAllocContext(options, true);

    DefineFrame(decl.Tok, etran.ReadsFrame(decl.Tok), [], builder, locals, null);

    // some initialization stuff;  // This is collected in builderInitializationArea
    // define frame;
    // if (*) {
    //   // The following is collected in constraintCheckBuilder:
    //   assume the where-clause for the bound variable
    //   check constraint is well-formed;
    //   assume constraint;
    //   do reads checks;
    // } else {
    //   // The following is collected in witnessCheckBuilder:
    //   check witness;
    // }

    // check well-formedness of the constraint (including termination, and delayed reads checks)
    var builderInitializationArea = CheckConstraintWellformedness(decl, context, whereClause, etran, locals, builder);

    // Check that the type is inhabited.
    // Note, the possible witness in this check should be coordinated with the compiler, so the compiler knows how to do the initialization
    Expression witnessExpr = null;
    var witnessCheckBuilder = new BoogieStmtListBuilder(this, options, context);
    witnessCheckBuilder.Add(new Bpl.CommentCmd($"check well-formedness of {decl.WhatKind} witness, and that it satisfies the constraint"));
    string witnessString = null;
    if (invariantTypeDecl != null && invariantTypeDecl.Owner.Members.Exists(member => member is MemberWitness)) {
      witnessCheckBuilder.Add(new Bpl.CommentCmd("the witness member is checked as a const of the type"));
    } else if (decl.Witness != null) {
      // check well-formedness of the witness expression (including termination, and reads checks)
      var ghostCodeContext = codeContext;
      codeContext = decl.WitnessKind == SubsetTypeDecl.WKind.Compiled ? new CallableWrapper(decl, false) : ghostCodeContext;
      CheckWellformedWithResult(decl.Witness, new WFOptions(null, true), locals, witnessCheckBuilder, etran,
        (returnBuilder, result) => {
          // check that the witness is assignable to the type of the given bound variable
          if (decl is SubsetTypeDecl) {
            // Note, for new-types, this has already been checked by CheckWellformed.
            CheckResultToBeInType(result.Origin, result, decl.Var.Type, locals, returnBuilder, etran);
          }

          // check that the witness is assignable to the type of the given bound variable
          CheckResultToBeInType(decl.Witness.Origin, decl.Witness, baseType, locals, witnessCheckBuilder, etran);
          // check that the witness expression checks out
          witnessExpr = decl.Constraint != null ? Unshared(Substitute(decl.Constraint, decl.Var, decl.Witness), decl.Constraint) : null;
          if (witnessExpr != null) {
            witnessExpr.SetOrigin(result.Origin);
            var desc = new WitnessCheck(witnessString, witnessExpr);
            SplitAndAssertExpression(returnBuilder, witnessExpr, etran, context, desc);
          }
        });
      codeContext = ghostCodeContext;
    } else if (decl is NewtypeDecl { InheritsBaseDefault: true } && decl.Constraint == null) {
      // Only an unconstrained declaration can inherit an established base default.
      // No source witness or existence assumption is fabricated for an empty base.
      witnessCheckBuilder.Add(Assert(InheritedInhabitanceOrigin(decl.Tok, baseType), Bpl.Expr.Literal(baseType.HasCompilableValue),
        new WitnessCheck("the base type has no known compiled default; provide a witness or witness *"), builder.Context));
    } else if (decl.WitnessKind == SubsetTypeDecl.WKind.CompiledZero) {
      var witness = Zero(decl.Tok, baseType);
      if (witness == null) {
        witnessString = "";
        witnessCheckBuilder.Add(Assert(decl.Tok, Bpl.Expr.False, new WitnessCheck(witnessString), builder.Context));
      } else {
        // before trying 0 as a witness, check that 0 can be assigned to baseType
        witnessString = Printer.ExprToString(options, witness);
        CheckResultToBeInType(decl.Tok, witness, baseType, locals, witnessCheckBuilder, etran, $"trying witness {witnessString}: ");
        witnessExpr = decl.Constraint != null ? Unshared(Substitute(decl.Constraint, decl.Var, witness), decl.Constraint) : null;
        if (witnessExpr != null) {
          witnessExpr.SetOrigin(decl.Tok);
          var desc = new WitnessCheck(witnessString, witnessExpr);
          SplitAndAssertExpression(witnessCheckBuilder, witnessExpr, etran, context, desc);
        }
      }
    }
    PathAsideBlock(decl.Origin, witnessCheckBuilder, builder);

    // The order of an order type (issue 211) is closed, but it must be well-formed: a comparison by it assumes its
    // can-call facts.
    if (DecreasesOrders.DeclaredOrder(decl as TopLevelDecl) is { } order) {
      var orderCheckBuilder = new BoogieStmtListBuilder(this, options, context);
      orderCheckBuilder.Add(new Bpl.CommentCmd($"check well-formedness of the order of {decl.WhatKind}"));
      CheckWellformed(order, new WFOptions(null, true), locals, orderCheckBuilder, etran);
      PathAsideBlock(decl.Origin, orderCheckBuilder, builder);
    }

    var s0 = builderInitializationArea.Collect(decl.Tok);
    var s1 = builder.Collect(decl.Tok);
    var implBody = new StmtList(new List<BigBlock>(s0.BigBlocks.Concat(s1.BigBlocks)), decl.Tok);

    if (EmitImplementation(attributes)) {
      // emit the impl only when there are proof obligations.
      QKeyValue kv = etran.TrAttributes(attributes, null);

      // A task is verified as part of a declaration of the program, which an InvariantTypeDecl is not
      AddImplementationWithAttributes(GetToken(invariantTypeDecl?.Owner as ICanVerify ?? decl), proc, implInParams, [], locals, implBody, kv);
    }

    // TODO: Should a checksum be inserted here?

    Contract.Assert(currentModule == decl.Module);
    Contract.Assert(CodeContextWrapper.Unwrap(codeContext) == decl);
    IsAllocContext = null;
    Reset();
  }

  private void SplitAndAssertExpression(BoogieStmtListBuilder witnessCheckBuilder, Expression witnessExpr,
    ExpressionTranslator etran, BodyTranslationContext context, WitnessCheck desc) {
    witnessCheckBuilder.Add(new Bpl.AssumeCmd(witnessExpr.Origin, etran.CanCallAssumptionForVerification(witnessExpr)));

    var lowering = options.Get(CommonOptionBag.ConsistentObligationChecks)
      ? LowerProposition(context, witnessExpr, etran) : null;
    List<SplitExprInfo> ss;
    bool splitHappened;
    if (lowering != null) {
      ss = lowering.Pieces.ToList();
      splitHappened = lowering.SplitHappened;
    } else {
      ss = TrSplitExpr(context, witnessExpr, etran, true, out splitHappened);
    }
    if (!splitHappened) {
      witnessCheckBuilder.Add(Assert(witnessExpr.Origin, lowering != null ? ss[0].E : etran.TrExpr(witnessExpr), desc, context));
    } else {
      foreach (var split in ss) {
        if (split.IsChecked) {
          var tok = witnessExpr.Origin is { } t
            ? new NestedOrigin(t, split.Tok, "this proposition could not be proved")
            : witnessExpr.Origin;
          witnessCheckBuilder.Add(AssertAndForget(witnessCheckBuilder.Context, tok, split.E, desc));
        }
      }
    }
  }

  private BoogieStmtListBuilder CheckConstraintWellformedness(RedirectingTypeDecl decl, BodyTranslationContext context,
    Bpl.Expr whereClause, ExpressionTranslator etran, Variables locals, BoogieStmtListBuilder builder) {
    var constraintCheckBuilder = new BoogieStmtListBuilder(this, options, context);
    var builderInitializationArea = new BoogieStmtListBuilder(this, options, context);
    if (decl.Constraint == null) {
      constraintCheckBuilder.Add(new Bpl.CommentCmd($"well-formedness of {decl.WhatKind} constraint is trivial"));
    } else {
      constraintCheckBuilder.Add(new Bpl.CommentCmd($"check well-formedness of {decl.WhatKind} constraint"));
      if (whereClause != null) {
        constraintCheckBuilder.Add(new Bpl.AssumeCmd(decl.Tok, whereClause));
      }
      var delayer = new ReadsCheckDelayer(etran, null, locals, builderInitializationArea, constraintCheckBuilder);
      delayer.DoWithDelayedReadsChecks(false, wfo => {
        CheckWellformedAndAssume(decl.Constraint, wfo, locals, constraintCheckBuilder, etran, "predicate subtype constraint");
      });
    }

    PathAsideBlock(decl.Origin, constraintCheckBuilder, builder);
    return builderInitializationArea;
  }
}
