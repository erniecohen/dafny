// RUN: %exits-with 2 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/977 : a constant of type D that nothing gives a value is a choice from the
// values of D, so a proof that the invariant of D uses must not read one.  Each module verified and proved false.

module ModuleConstant {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  ghost const c: D
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var d := c; assert d == d; }                       // error
  method Bad() ensures false { M(); }
}

module StaticConstant {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  class K { static ghost const c: D }
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var d := K.c; assert d == d; }                     // error
  method Bad() ensures false { M(); }
}

module ConstantOfGenericClass {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  class K<T(00)> { static ghost const c: T }
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var d := K<D>.c; assert d == d; }                  // error
  method Bad() ensures false { M(); }
}

module ConstantOfContainingType {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  datatype E = E(d: D)
  ghost const e: E
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var d := e.d; assert d == d; }                     // error
  method Bad() ensures false { M(); }
}

module ConstantOfDatatype {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  datatype E = E { ghost const z: D }
  ghost predicate P() ensures false { M(E); false }
  lemma M(g: E) ensures false { var d := g.z; assert d == d; }                 // error
  method Bad() ensures false { M(E); }
}

module ConstantOfNewtype {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  newtype N = int { ghost const z: D }
  ghost predicate P() ensures false { M(0); false }
  lemma M(g: N) ensures false { var d := g.z; assert d == d; }                 // error
  method Bad() ensures false { M(0); }
}

module Havoc {
  datatype D = D(f: int) {
    invariant P()
    ghost witness D(0)
  }
  ghost predicate P() ensures false { M(); false }
  lemma M() ensures false { var d: D := *; assert d == d; }                     // error
  method Bad() ensures false { M(); }
}
