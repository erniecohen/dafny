// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/982 : the initializer of a constant is checked for the same values of the
// enclosing type for which the constant is then known to be in its type.  A constant that an invariant uses is a raw
// member, checked for all raw values; any other one is known to be in its type only for values that satisfy the
// invariants.

module RawMember {
  datatype A = A(x: int, y: int) {
    invariant cc > 0
    witness A(1, 1)
    const cc: nat := x                                 // error
  }
  method Bad() ensures false {
    var a: raw A := A(-5, 0);
    assert a.cc >= 0;
  }
}

module DivisionByZero {
  datatype A = A(x: int, y: int) {
    invariant x > 0
    invariant cc > 0
    witness A(1, 1)
    const cc: int := 10 / x                            // error
  }
  method Main() {
    var a: raw A := A(0, 0);
    print a.cc;
  }
}

module NotRawMember {
  datatype A = A(x: int, y: int) {
    invariant x > 0
    witness A(1, 1)
    const cc: nat := x
    const me: A := this
  }
  method Bad() ensures false {
    var a: raw A := A(-5, 0);
    assert a.cc >= 0;                                  // error: a is not an A
  }
  method Bad2() ensures false {
    var a: raw A := A(-5, 0);
    assert a.me.x > 0;                                 // error: a is not an A
  }
}

module Newtype {
  newtype N = int {
    invariant cc >= 0
    witness 0
    ghost const cc: nat := this as int                 // error
  }
  method Bad() ensures false {
    ghost var a: raw N := -5;
    assert a.cc >= 0;
  }
}

module Class {
  class A {
    const x: int
    const cc: nat := x                                 // error
    invariant cc >= 0
    constructor() ensures x == -5 { x := -5; }
  }
  class B {
    const x: int
    const cc: nat := x
    invariant x >= 0
    constructor() ensures x == -5 { x := -5; }         // error: invariant
  }
  method Bad() ensures false { var b := new B(); assert b.cc >= 0; }
}

module InheritedFromTrait {
  trait P extends object {
    const x: int
    const cc: nat := x                                 // error
    invariant cc >= 0
  }
  class C extends P {
    constructor() ensures x == -5 { x := -5; }
  }
  trait Q extends object {
    const x: int
    const cc: nat := x
    const me: Q := this
    invariant x >= 0
  }
  class D extends Q {
    constructor() ensures x == -5 { x := -5; }         // error: invariant
  }
  trait G {
    function X(): int
    const cc: nat := if X() >= 0 then X() else 0
    const k: int := 3
    invariant k > 2
  }
  datatype E extends G = E(z: int) {
    invariant z > 1
    function X(): int { z }
    const dd: nat := z
  }
  method Bad(e: raw E) ensures false {
    assert e.dd >= 0;                                  // error: e is not an E
  }
}

// An invariant that a refining module adds may make an inherited constant a raw member
module Base {
  datatype A = A(x: int) {
    invariant x > 0
    const ee: nat := x                                 // error, in Refining only
  }
}
module Refining refines Base {
  datatype A ... {
    invariant ee >= 0
  }
}

module Accepted {
  datatype A<T> = A(x: int, t: T) {
    invariant x > 0
    invariant dd > 0
    const cc: nat := x
    const dd: int := x
    const me: A<T> := this
    function F(): nat { cc + me.x }
    lemma L() ensures cc > 0 && me.cc == x { }
  }
  method Use<T>(a: A<T>, t: T) returns (n: nat) {
    assert a.me == a && a.dd == a.x;
    var r: raw A<T> := A(-3, t);
    assert r.dd == -3;
    n := a.cc;
    var s: raw A<T> := A(3, t);
    n := s.cc;
  }
  class K {
    const x: int
    const cc: nat := x
    const plain: nat
    invariant x >= 0
    constructor(n: nat) ensures x == n { x := n; plain := n; new; assert cc == n; }
  }
  method UseK(j: K, r: raw K) returns (n: nat) {
    var k := new K(4);
    assert k.cc == 4;
    n := j.cc;
    n := r.plain;
  }
  lemma Vacuity<T>(a: A<T>, k: K) ensures false { }    // error
  lemma VacuityRaw<T>(a: raw A<T>, k: raw K) ensures false { } // error
}
