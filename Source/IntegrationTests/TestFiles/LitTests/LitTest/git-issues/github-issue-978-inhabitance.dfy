// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-newtypes --extended-newtype-bases "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-newtypes --extended-newtype-bases --relax-definite-assignment "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/978 , where the inherited code relies on the type having a value, which it
// may not have with the invariant that the refining module adds.  Each Bad proved false.

module A1 {
  datatype D = D(f: int)
  class C {
    ghost var d: D
    constructor() { }                                                             // error, in B1
  }
  method Any() returns (ghost d: D) { var c := new C(); d := c.d; }
}
module B1 refines A1 {
  datatype D ... { invariant false }
  method Bad() ensures false { ghost var d := Any(); assert d == d; }
}

// a field whose type is built from the type with the invariant, in a constructor with "new;"
module A2 {
  datatype D = D(f: int)
  datatype O = O(d: D)
  class C {
    ghost var o: O
    constructor() { new; }                                                        // error, in B2
  }
  method Any() returns (ghost d: D) { var c := new C(); d := c.o.d; }
}
module B2 refines A2 {
  datatype D ... { invariant false }
  method Bad() ensures false { ghost var d := Any(); assert d == d; }
}

module A3 {
  datatype D = D(f: int)
  method Any() returns (ghost d: D) { var a := new D[1]; d := a[0]; }             // error, in B3
}
module B3 refines A3 {
  datatype D ... { invariant false }
  method Bad() ensures false { ghost var d := Any(); assert d == d; }
}

// a subset type without a witness
module A4 {
  newtype N = int
  type S = n: N | true                                                            // error, in B4
  method Any() returns (ghost n: N) { ghost var s: S :| true; n := s; }
}
module B4 refines A4 {
  newtype N ... { invariant false }
  method Bad() ensures false { ghost var n := Any(); assert n == n; }
}

// a local variable and an out-parameter: with --relax-definite-assignment, the error is in B5 only
module A5 {
  datatype D = D(f: int)
  method Local() returns (ghost e: D) { ghost var d: D; e := d; }                 // error
  method Out() returns (ghost d: D) { }                                           // error
}
module B5 refines A5 {
  datatype D ... { invariant false }
  method Bad() ensures false { ghost var d := Local(); assert d == d; }
  method Bad2() ensures false { ghost var d := Out(); assert d == d; }
}

// a newtype without a constraint, which has the default value of its base type
module A6 {
  newtype N = int
  newtype M = N                                                                   // error, in B6
  method Any() returns (ghost n: N) { ghost var m: M :| true; n := m as N; }
}
module B6 refines A6 {
  newtype N ... { invariant false }
  method Bad() ensures false { ghost var n := Any(); assert n == n; }
}

// Accepted: the type still has a value
module Base {
  datatype D = D(f: int)
  type S = d: D | true witness D(3)
  class C {
    var d: D
    ghost var o: S
    constructor() { }
  }
  method Array() returns (d: D) { var a := new D[1]; d := a[0]; }
  method Vacuity() ensures false { var c := new C(); var d := Array(); }          // error, here only
}
module Refining refines Base {
  datatype D ... { invariant f > 0 witness D(1) }
  method More() returns (r: int) ensures r > 0 { var c := new C(); r := c.d.f; }
  method Vacuity2() ensures false { var c := new C(); var d := Array(); }         // error
}
