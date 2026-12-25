// Used by github-issue-875.dfy: an inherited iterator that uses a bounded callable is checked again in the refining
// module, like a method, since a call in its body may have got a bound

module Base {
  trait S {
    function Use(f: int -> int): int
      decreases {:global} 0
      decreases {:callback f} 0
  }
  type C {
    function Use(f: int -> int): int { 0 }
  }
  class H {
    const f: bounded<nat, (int -> int)>
    constructor (g: bounded<nat, (int -> int)>) { f := g; }
  }
  method InMethod(c: C, h: H) {
    var x := c.Use(h.f.erase); // error (in Refined)
  }
  iterator InIterator(c: C, h: H) {
    var x := c.Use(h.f.erase); // error (in Refined)
  }
  // Positive control: makes no call that gets a bound
  iterator NoCall(h: H) yields (ghost n: nat) {
    n := h.f.bound;
    yield;
  }
}

module Refined refines Base {
  class C extends S { constructor () {} }
}
