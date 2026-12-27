// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/978 : a refining module that adds an invariant to a type leaves it with
// fewer values, so an inherited proof about which values the type has must be made again.  In each pair of modules, the
// refining module kept the proof, and its Bad proved false.

module A1 {
  datatype D = D(f: int)
  lemma Any(x: int) ensures exists d: D :: d.f == x { var d := D(x); }            // error, in B1
}
module B1 refines A1 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { Any(0); }
}

module A2 {
  datatype D = D(f: int)
  lemma Any(x: int) ensures !forall d: D :: d.f != x { var d := D(x); assert d.f == x; } // error, in B2
}
module B2 refines A2 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { Any(0); }
}

module A3 {
  datatype D = D(f: int)
  lemma Any(x: int) ensures x in (iset d: D | true :: d.f) { var d := D(x); assert d.f == x; } // error, in B3
}
module B3 refines A3 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { Any(0); }
}

// through a predicate
module A4 {
  datatype D = D(f: int)
  ghost predicate Has(x: int) { exists d: D :: d.f == x }
  lemma Any(x: int) ensures Has(x) { assert D(x).f == x; }                        // error, in B4
}
module B4 refines A4 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { Any(0); assert Has(0); }
}

// through a subset type, whose constraint has a new meaning in the refining module
module A5 {
  datatype D = D(f: int)
  type S = x: int | exists d: D :: d.f == x ghost witness (assert D(0).f == 0; 0) // error, in B5
  function F(x: int): S { assert D(x).f == x; x }                                 // error, in B5
}
module B5 refines A5 {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma Bad() ensures false { var s: S := F(0); assert exists d: D :: d.f == s; }
}

// a newtype
module A6 {
  newtype N = int
  ghost predicate Is(d: N, x: int) { d as int == x }
  lemma Any(x: int) ensures exists d: N :: Is(d, x) { assert Is(x as N, x); }     // error twice, in B6
}
module B6 refines A6 {
  newtype N ... { invariant this as int > 0 witness 1 }
  lemma Bad() ensures false { Any(0); var d: N :| Is(d, 0); }
}

// a value that the verifier chooses
module A7 {
  datatype D = D(f: int)
  lemma Any() returns (e: D) { var d: D :| true; e := d; }                        // error, in B7
}
module B7 refines A7 {
  datatype D ... { invariant false }
  lemma Bad() ensures false { var d := Any(); assert d == d; }
}

// Accepted: the inherited proofs hold in the refining module, too

module Base {
  datatype D = D(f: int) {
    function Get(): int { f }
  }
  lemma Three() ensures exists d: D :: d.f == 3 { assert D(3).f == 3; }
  lemma All() ensures forall d: D :: d.f == d.Get() { }
  method Use(d: D) returns (r: int) ensures r == d.f { r := d.Get(); }
  method Convert(x: int) returns (d: D) requires x > 0 { d := D(x); }
  lemma Vacuity() ensures false { var d: D :| true; }                             // error, here and in Refining
  lemma VacuityOfParameter(d: D) ensures false { }                                // error, here only
}
module Refining refines Base {
  datatype D ... { invariant f > 0 witness D(1) }
  lemma More(d: D) ensures d.Get() > 0 { }
}
