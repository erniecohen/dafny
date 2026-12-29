// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// A module may refine an opaque function that has a body, for example to add a postcondition. The function stays opaque.

module A {
  opaque function F(): int { 1 }
  opaque predicate P(x: int) { x > 0 }
  function {:opaque} WithAttribute(): int { 3 }
  lemma InA() ensures F() == 1 { reveal F(); }
  class K {
    opaque twostate function TwoState(): int { 5 }
    static opaque function Static(): int { 6 }
  }
}

module B refines A {
  function F(): int ensures F() == 1
  predicate P(x: int) ensures x == 7 ==> P(x)
  function WithAttribute(): int ensures WithAttribute() > 0
  class K ... {
    twostate function TwoState(): int ensures TwoState() > 0
    static function Static(): int ensures Static() > 0
    twostate lemma Reveals()
      ensures TwoState() == 5 && Static() == 6
    {
      reveal TwoState();
      reveal Static();
    }
  }
  lemma Posts() ensures F() == 1 && P(7) && WithAttribute() > 0 { assert P(7); }
  lemma Reveals() ensures P(1) && WithAttribute() == 3 { reveal P(); reveal WithAttribute(); }
}

// More than one step, and a step without a declaration of the function.
module C refines B {
  lemma Inherited() ensures P(2) { reveal P(); }
}
module D refines C {
  predicate P(x: int) ensures x == 8 ==> P(x)
  lemma Reveals2() ensures P(1) { reveal P(); }
}

// A type parameter
module Generic {
  class K { opaque function G<X>(x: X): X { x } }
}
module Generic' refines Generic {
  class K ... {
    function G<X>(x: X): X ensures G(x) == x
    lemma L() ensures G(3) == 3 {}
  }
}

module StillOpaque refines A {
  predicate P(x: int) ensures x == 7 ==> P(x)
  function WithAttribute(): int ensures WithAttribute() > 0
  lemma Hidden() ensures P(1) {}  // error
  lemma HiddenToo() ensures WithAttribute() == 3 {}  // error
  function F(): int ensures F() == 2  // error
}
module StillOpaqueInD {
  import D
  lemma Hidden() ensures D.P(1) {}  // error
  lemma Revealed() ensures D.P(1) { reveal D.P(); }
}
