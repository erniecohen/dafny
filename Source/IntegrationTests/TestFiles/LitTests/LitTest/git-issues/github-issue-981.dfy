// RUN: %exits-with 2 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/981 : the witness of a type D shows that D has a value, so it must not use
// that D has one.  Each module verified and proved false.  github-issue-981-modules.dfy has the case of two modules.

module Choice {
  datatype D = D(f: int) {
    invariant false
    ghost witness W()
  }
  ghost function W(): D { var d: D :| true; d }                                 // error
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module Constant {
  datatype D = D(f: int) {
    invariant false
    ghost witness c                                                                 // error
  }
  ghost const c: D
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module TypeArgument {
  datatype D = D(f: int) {
    invariant false
    ghost witness Any<D>()
  }
  ghost function Any<X(00)>(): X { var x: X :| true; x }                        // error
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module Proof {
  datatype D = D(f: int) {
    invariant false
    ghost witness (L(); D(0))
  }
  lemma L() ensures false { var d: D; assert d == d; }                          // error
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module Quantifier {
  datatype D = D(f: int) {
    invariant false
    ghost witness (assert exists d: D :: d == d; D(0))                          // error
  }
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module ContainingType {
  datatype D = D(f: int) {
    invariant false
    ghost witness (var o: O<D> :| true; o.x)                                         // error
  }
  datatype O<X> = O(x: X)
  lemma Bad() ensures false { var d: D :| true; assert d == d; }
}

module TwoTypes {
  datatype D = D(f: int) {
    invariant false
    ghost witness W()
  }
  ghost function W(): D ensures false { LE(); D(0) }
  lemma LE() ensures false { var e: E :| true; assert e == e; }
  datatype E = E(f: int) {
    invariant false
    ghost witness V()
  }
  ghost function V(): E ensures false { LD(); E(0) }
  lemma LD() ensures false { var d: D :| true; assert d == d; }                 // error
  lemma Bad() ensures false { LD(); }
}

module OfNewtype {
  newtype N = x: int | true {
    invariant false
    ghost witness W()
  }
  ghost function W(): N { var d: N :| true; d }                                 // error
  lemma Bad() ensures false { var n: N :| true; assert n == n; }
}

module Compiled {
  datatype D = D(f: int, g: int) {
    invariant f > 0
    witness W()
  }
  const c: D
  function W(): D { c }                                                         // error
  method Main() {
    var d: D := c;
    assert d.f > 0;
    print 10 / d.f, "\n";                                                       // this divided by zero
  }
}
