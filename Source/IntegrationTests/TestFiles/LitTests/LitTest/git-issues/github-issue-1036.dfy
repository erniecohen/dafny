// RUN: %exits-with 4 %verify --type-system-refresh:false --general-traits:legacy --general-newtypes:false "%s" > "%t"
// RUN: %exits-with 4 %verify "%s" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1036-circular.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-circular-inhabitants "%S/Inputs/github-issue-1036-circular.dfy" >> "%t"
// NONUNIFORM: Compares the verifier with two compilers; the grounding constructor is chosen before the compiler
// RUN: %exits-with 0 %run --type-system-refresh:false --general-traits:legacy --general-newtypes:false "%S/Inputs/github-issue-1036-run.dfy" >> "%t"
// RUN: %exits-with 0 %run --type-system-refresh:false --general-traits:legacy --general-newtypes:false --target:java "%S/Inputs/github-issue-1036-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1036: asking whether a datatype has a value followed its grounding
// constructor, A, through the type T, which is opaque where the datatype is declared, back to the datatype, forever, in
// a module that knows that T<X> is X. Modules J crashed the verifier.

module M {
  export Opaque provides T
  export reveals T
  type T(0)<X(0)> = X
}

// T<D> has a value only if D has one, so the grounding constructor of D is B.
module I {
  import M`Opaque
  datatype D = A(x: M.T<D>) | B(y: int)
}
module J {
  import M
  import I
  method Q<X(0)>() { }
  method P() {
    var e: I.D := I.B(3);
    var d: I.D := *;
    Q<I.D>();
    print e, d;
  }
  lemma Control(d: I.D) ensures false { }  // error
}

// Nothing promises that T<X> has a value, so D may have none.
module OpaqueWithoutPromise {
  module M {
    export Opaque provides T
    export reveals T
    type T<X> = X
  }
  module I {
    import M`Opaque
    datatype D = A(x: M.T<D>) | B(y: int)
    datatype E = E(x: M.T<E>)
  }
  module J {
    import M
    import I
    method P() {
      var e: I.D := I.B(3);
      print e;
    }
    method Local() {
      var e: I.E := *;
      print e;  // error: e has not been assigned
    }
  }
}

// Controls: these datatypes have values.
module Controls {
  type Opaque(00)<X(00)>
  ghost function Get<X(00)>(): seq<X> { [var x: X :| true; x] }
  type One<X(00)> = s: seq<X> | |s| == 1 ghost witness Get<X>()
  type Any<X> = s: seq<X> | |s| < 9 witness []
  datatype Other = A(s: One<Other>) | B
  datatype Sequence = A(s: One<seq<Sequence>>)
  datatype NoPromise = A(s: Any<NoPromise>)
  datatype Wrap<X(00)> = Wrap(s: One<X>)
  datatype Two = A(s: Wrap<Two>, t: Opaque<Two>) | B(m: Mutual)
  datatype Mutual = A(t: Two) | B(o: Opaque<Two>) | C(i: Opaque<int>)
  method Q<X(00)>() { }
  method P() {
    Q<Other>(); Q<Sequence>(); Q<NoPromise>(); Q<Wrap<int>>(); Q<Two>(); Q<Mutual>();
  }
  lemma Control() ensures false {  // error
    var o: Other :| true; var s: Sequence :| true; var n: NoPromise :| true; var t: Two :| true; var m: Mutual :| true;
  }
}
