// RUN: %exits-with 2 %verify --type-system-refresh --member-invariants --recursive-modules "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/981 , where the witness and what it uses are in two modules, each of which
// imports the other

module A {
  import B
  datatype D = D(f: int) {
    invariant false
    ghost witness B.W()
  }
}
module B {
  import A
  ghost function W(): A.D { var d: A.D :| true; d }                               // error
  lemma Bad() ensures false { var d: A.D := W(); assert d == d; }
}
