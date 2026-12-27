// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The other ways in which an inherited proof may depend on which values a type has (see github-issue-978.dfy).  In each
// pair of modules, the proof holds in the first module and must be made again, and fail, in the second.  (The verifier does
// not find the one in A8.)

// a type test
module A1 {
  datatype D = D(f: int) { invariant f >= 0 witness D(1) }
  lemma Any(r: raw D) requires r.f >= 0 ensures r is D { }                        // error, in B1
}
module B1 refines A1 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { var r: raw D := D(0); Any(r); var d: D := r; }
}

// a type argument of a function
module A2 {
  datatype D = D(f: int)
  ghost predicate Single<T(!new)>() { forall s: seq<T> :: |s| == 2 ==> s[0] == s[1] }
  lemma Any() ensures !Single<D>() { var s: seq<raw D> := [D(0), D(1)]; assert |s| == 2 && s[0] != s[1]; } // error, in B2
}
module B2 refines A2 {
  datatype D ... { invariant f == 1 witness D(1) }
  lemma Bad() ensures false { Any(); assert forall s: seq<D> :: |s| == 2 ==> s[0] == s[1]; }
}

// a type argument of the class of a constant
module A3 {
  datatype D = D(f: int)
  class K<T(!new)> { static ghost const single: bool := forall s: seq<T> :: |s| == 2 ==> s[0] == s[1] }
  lemma Any() ensures !K<D>.single { var s: seq<raw D> := [D(0), D(1)]; assert |s| == 2 && s[0] != s[1]; } // error, in B3
}
module B3 refines A3 {
  datatype D ... { invariant f == 1 witness D(1) }
  lemma Bad() ensures false { Any(); assert forall s: seq<D> :: |s| == 2 ==> s[0] == s[1]; }
}

// a type argument of a lemma
module A4 {
  datatype D = D(f: int)
  lemma Single<T(!new)>() returns (b: bool) ensures b == forall s: seq<T> :: |s| == 2 ==> s[0] == s[1] { b := forall s: seq<T> :: |s| == 2 ==> s[0] == s[1]; }
  lemma Any() returns (b: bool) ensures !b { b := Single<D>(); var s: seq<raw D> := [D(0), D(1)]; assert |s| == 2 && s[0] != s[1]; } // error, in B4
}
module B4 refines A4 {
  datatype D ... { invariant f == 1 witness D(1) }
}

// a "forall" statement
module A5 {
  datatype D = D(f: int)
  ghost predicate Q(x: int)
  lemma {:axiom} Q'(d: D) ensures Q(d.f)
  lemma Any() ensures Q(0) { forall d: D ensures Q(d.f) { Q'(d); } assert Q(D(0).f); } // error twice, in B5
}
module B5 refines A5 {
  datatype D ... { invariant f > 0 witness D(1) }
  ghost predicate Q(x: int) { x > 0 }
  lemma Bad() ensures false { Any(); }
}

// ":|" in an expression
module A6 {
  datatype D = D(f: int)
  ghost function Any(): int { assert D(0).f == 0; var d: D :| d.f == 0; d.f }     // error, in B6
}
module B6 refines A6 {
  datatype D ... { invariant f > 0 witness D(1) }
}

// a type with a component of the type that has the invariant
module A7 {
  datatype D = D(f: int)
  datatype E = E(d: D)
  lemma Any(x: int) ensures exists e: E :: e.d.f == x { assert E(D(x)).d.f == x; } // error, in B7
}
module B7 refines A7 {
  datatype D ... { invariant f > 0 witness D(1) }
}

// a trait that the type extends
module A8 {
  trait T { }
  datatype D extends T = D(f: int)
  lemma Any() ensures exists s: seq<T> :: |s| == 1 && s[0] == D(0) {              // error, in A8, too
    var s: seq<raw D> := [D(0)]; assert |s| == 1 && s[0] == D(0);
  }
}
module B8 refines A8 {
  datatype D ... { invariant f > 0 witness D(1) }
}

// the specification of a lemma that is called, which holds in both modules
module A9 {
  datatype D = D(f: int)
  lemma Has(x: int) returns (b: bool) ensures b == exists d: D :: d.f == x { b := exists d: D :: d.f == x; }
  lemma Any() returns (b: bool) ensures b { b := Has(0); assert D(0).f == 0; }    // error, in B9
}
module B9 refines A9 {
  datatype D ... { invariant f > 0 witness D(1) }
}

// a constant and a function, one through the other
module A10 {
  datatype D = D(f: int)
  ghost const has: bool := Has(0)
  ghost predicate Has(x: int) { exists d: D :: d.f == x }
  lemma Any() ensures has { assert D(0).f == 0; }                                 // error, in B10
}
module B10 refines A10 {
  datatype D ... { invariant f > 0 witness D(1) }
}
