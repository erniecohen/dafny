// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-traits=datatype --refinement-extends "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/978 , where the refining module adds the invariant through a parent trait

module A {
  trait T { }
  datatype D extends T = D(f: int)
  lemma Any(x: int) ensures exists d: D :: d.f == x { var d := D(x); }            // error, in B
}
module B refines A {
  trait U { const k: int := -1 invariant k > 0 }
  trait T ... extends U { }
  lemma Bad() ensures false { Any(0); }
}

// Accepted: the parent has no invariant
module B' refines A {
  trait U { const k: int := -1 }
  trait T ... extends U { }
  lemma Good() ensures exists d: D :: d.f == 0 { Any(0); }
  lemma Vacuity(d: D) ensures false { }                                           // error
}
