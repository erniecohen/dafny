// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1002-constant.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1002-constant.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1002-memory.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1002-memory.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1002): generic code can store a function in a
// constant whose type is a type parameter.  So the type arguments decide whether the function can
// reach the object that holds it, or whether it reads the heap.

module Generic {
  class Holder<!T> {
    const t: T
    constructor (t: T) { this.t := t; }
  }
  class Function<!A, B> {
    const f: A -> B
    constructor (f: A -> B) { this.f := f; }
  }
  trait Constant<!T> extends object { const t: T }
  class FromTrait<!T> extends Constant<T> {
    constructor (t: T) { this.t := t; }
  }
  method Hold<T>(t: T) returns (o: object) { o := new Holder<(int, T)>((0, t)); }

  // An implementation holds the values, which a call of the trait's member does not show
  trait Holds {
    method Put<T>(t: T) returns (o: object)
    function Zero<T>(t: T): int
  }
  class PutsInHolder extends Holds {
    constructor () {}
    method Put<T>(t: T) returns (o: object) { o := new Holder(t); }
    function Zero<T>(t: T): int { 0 } by method { var h := new Holder(t); return 0; }
  }
  // The values of T are arguments of a function in one constant only
  class Both<!T> {
    const t: T
    const f: T -> int
    constructor (t: T, f: T -> int) { this.t, this.f := t, f; }
  }
}
replaceable module Replaced { method Put<T>(t: T) returns (o: object) }
module Replacement replaces Replaced {
  import Generic
  method Put<T>(t: T) returns (o: object) { o := new Generic.Holder(t); }
}

module Rejected {
  import opened Generic
  import Replaced
  method Reads(f: () ~> bool) { var h := new Holder(f); }
  method Reaches(f: object -> int) { var h := new Holder(f); }
  method Argument(f: object -> int) { var h := new Function(f); }
  method ThroughTrait(f: object -> int) { var h := new FromTrait(f); }
  method ThroughMethod(f: object -> int) { var h := Hold(f); }
  method ThroughOverride(p: Holds, f: object -> int) { var h := p.Put(f); }
  method ThroughFunctionByMethod(p: Holds, f: object -> int) { var n := p.Zero(f); }
  method ThroughBoth(o: object) { var h := new Both(o, _ => 0); }
  method ThroughReplacement(f: object -> int) { var h := Replaced.Put(f); }

  datatype Header = Header(h: Holder<object -> bool>)

  // The constant of the argument leads to the same object
  class C {
    const h: Holder?<C -> int>
  }
}

module RejectedOtherClass {
  import opened Generic
  class C {
    const d: D?
  }
  class D {
    const f: Function?<seq<C>, int>
  }
}

module RejectedSubsetArgument {
  import opened Generic
  // A subset type in the type arguments does not make it another object
  class C {
    const d: Function?<(D, int), int>
  }
  class D {
    const f: Function?<(D, nat), int>
  }
}

module RejectedLargerInstantiation {
  import opened Generic
  // The search does not follow Grow forever, and does not miss what it leaves out
  class Grow<!X> {
    const n: Grow?<(X, X)>
    const k: X
    constructor (k: X) { this.n := null; this.k := k; }
  }
  method M(f: Grow<Holder<int>> -> int) { var h := new Holder(f); }
}

module Accepted {
  import opened Generic
  import Replaced
  method Plain(o: object) {
    var h1 := new Holder(1);
    var h2 := new Holder([o]);
    var h3 := new Holder(h1);
    var h4 := new Holder(h3);
    var h5 := new Holder((x: int) => x);
    var h6 := new FromTrait((x: seq<bool>) => x);
    var h7 := Hold((x: int) => o);
    var h8 := Replaced.Put((x: int) => x);
  }
  // Objects of the same class, but not of the same type, cannot be the object that holds the function
  method OtherInstance() {
    var h1 := new Function((h: Function<int, int>) => 0);
    var h2 := new Function((h: Holder<Function<int, int>>) => h.t.f(3));
    var h3 := new Holder((h: Holder<int>) => h.t);
    var h4 := Hold((h: Holder<int -> int>) => h.t(3));
    var h5 := new Function((h: Function<Function<int, int>, int>) => 0);
  }
  method OtherInstanceOfParameter<T>() {
    var h := new Function((h: Function<(T, int), int>) => 0);
  }
  class Zero<!T> {
    const f: T -> int := _ => 0 // the same function in every object
    constructor () {}
  }
  method Initializer() { var z := new Zero<object>(); }
  class Mutable {
    var h: Function?<Mutable, int> // cannot be reached without reading the heap
  }
  method ThroughMemory(f: Mutable -> int) { var h := new Function(f); }
  method Id<T>(t: T) returns (r: T) { r := t; }
  method CallResults(a: array<int -> bool>, f: int -> bool, g: () ~> bool) requires a.Length == 1 modifies a {
    a[0] := Id(f);
    var l := Id(g);
  }
  class C {
    const h: Function?<int, int>
  }
  method OtherClass(f: C -> int) { var h := new Function(f); }
  // Each call instantiates the type parameter with a larger type
  method Grow<T>(n: nat, t: T) {
    var h := new Holder(t);
    if n > 0 { Grow(n - 1, (t, t)); }
  }
  method CallGrow() { Grow(3, (x: int) => x); }
}
