// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh=true --general-newtypes=true --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh=true --general-newtypes=true --member-invariants --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// A datatype witness is checked against the member invariant under B3 as natively
// (https://github.com/erniecohen/dafny/issues/764). The witness's type axiom and definition stay out of
// checks that do not read the witness, so a bad witness cannot prove false.

module BadGhostWitness {
  datatype U = MkU(n: int) {
    invariant n > 0
    ghost witness MkU(0) // Error: invariant might not hold
  }
  lemma L(u: U) ensures false {} // Error: neither backend proves false
}

module GoodWitness {
  datatype U = MkU(n: int) {
    invariant n > 0
    ghost witness MkU(1)
  }
  lemma Positive(u: U) ensures u.n > 0 {}
  method Vacuity() {
    assert false; // Error: the valid witness adds nothing false
  }
}

module BadCompiledWitness {
  datatype U = MkU(n: int) {
    invariant n > 0
    witness MkU(0) // Error: invariant might not hold
  }
  lemma L(u: U) ensures false {} // Error
}

abstract module AbstractU {
  type U(00) {
    invariant false
  }
}
module RefinedU refines AbstractU {
  datatype U = MkU(n: int) {
    ghost witness MkU(0) // Error: invariant might not hold
  }
  lemma L(u: U) ensures u.n == 7 {} // Verifies on both: the invariant is false, so U is empty
}
