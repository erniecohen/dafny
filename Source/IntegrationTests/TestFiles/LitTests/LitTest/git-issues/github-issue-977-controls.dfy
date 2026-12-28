// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Controls for https://github.com/erniecohen/dafny/issues/977 : what an invariant may read, and what others may

module Accepted {
  const limit: nat
  const table: seq<int> := [1, 2, 3]
  const origin: raw D := D(1)                          // it has an initializer
  datatype D = D(f: int) {
    invariant f > 0
    invariant Fits(f)
    witness D(1)
    static const Least: D := D(1)
  }
  ghost predicate Fits(x: int) { limit >= 0 && table[2] + origin.f > 3 && x > 0 }
  ghost const some: D                                  // no invariant uses it
  lemma Use() ensures some.f > 0 { var d: D :| true; assert d.f > 0; }
  lemma Vacuity() ensures false { var d := some; }     // error
}
