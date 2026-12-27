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
  trait Holds { method Put<T>(t: T) returns (o: object) }
  class PutsInHolder extends Holds {
    constructor () {}
    method Put<T>(t: T) returns (o: object) { o := new Holder(t); }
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
  method ThroughReplacement(f: object -> int) { var h := Replaced.Put(f); }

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
