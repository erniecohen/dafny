// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Controls for https://github.com/erniecohen/dafny/issues/976 : an invariant may use proofs in all these places, if
// they do not choose a value of its type

module Accepted {
  datatype D = D(f: int, kids: seq<D>) {
    invariant P(f)
    invariant forall k <- kids :: k.f < f
    invariant Sum(kids, 0) >= 0
    witness D(1, [])
  }
  ghost predicate P(x: int, y: int := (Fact(3); 0)) decreases (Fact(5); 0) {
    var s: S :| true; Choose<S>(); s > 2 && c > 2 && x > 0
  }
  function Sum(kids: seq<D>, from: nat := 0): int
    requires from <= |kids|
    ensures Sum(kids, from) >= 0
    decreases |kids| - from
  {
    if from == |kids| then 0 else Square(kids[from].f) + Sum(kids, from + 1)
  }
  function Square(x: int): int ensures Square(x) >= 0 { Fact(x); x * x }
  lemma Fact(x: int) ensures x * x >= 0 { }
  type S = x: int | x > 2 ghost witness (Fact(3); 3)
  ghost const c: S
  lemma Choose<T(00)>() ensures exists t: T :: t == t { var t: T :| true; assert t == t; }
}

module Uses {
  import opened Accepted
  method Use(d: D) {
    assert P(d.f);
    if |d.kids| > 0 {
      assert d.kids[0].f < d.f;
    }
    assert false;                                      // error: nothing above is contradictory
  }
  lemma Vacuity() ensures false { var d: D :| true; }  // error
}
