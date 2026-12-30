// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// An inherited proof may depend on which values a type has through a definition that its code does not name, such as an
// override of a function that it calls (see github-issue-978-dependence.dfy).  In each pair of modules, the proof holds in
// the first module and must be made again, and fail, in the second.  Bad would otherwise prove false.

// an override in a datatype
module A1 {
  datatype P = P(x: int)
  trait T { ghost predicate f() ghost predicate g() }
  datatype D extends T = D {
    ghost predicate f() { exists p: P :: p.x == -1 }
    ghost predicate g() { exists p: P :: p.x == 1 }
  }
  lemma L(t: T) requires t is D ensures t.f() { assert P(-1).x == -1; var d := t as D; } // error, in B1
  lemma Selected(t: T) requires t is D ensures (t.f)() { assert P(-1).x == -1; var d := t as D; } // error, in B1
  lemma Param<X extends T>(x: X, t: T) requires x as T == t && t is D ensures (x as T).f() { assert P(-1).x == -1; var d := t as D; } // error, in B1
  lemma Holds(t: T) requires t is D ensures t.g() { assert P(1).x == 1; var d := t as D; }
}
module B1 refines A1 {
  datatype P ... { invariant x >= 0 }
  lemma Bad() ensures false { var d: T := D; L(d); assert (d as D).f(); var p: P :| p.x == -1; }
}

// an override in a class
module A2 {
  datatype P = P(x: int)
  trait T extends object { ghost function f(): bool }
  class D extends T { constructor() { } ghost function f(): bool { exists p: P :: p.x == -1 } }
  lemma L(t: T, d: D) requires t == d ensures t.f() { assert P(-1).x == -1; }     // error, in B2
}
module B2 refines A2 {
  datatype P ... { invariant x >= 0 }
  lemma Bad(d: D) ensures false { L(d, d); assert d.f(); var p: P :| p.x == -1; }
}

// an override of a twostate predicate
module A3 {
  datatype P = P(x: int)
  trait T extends object { twostate predicate f() }
  class D extends T { constructor() { } twostate predicate f() { exists p: P :: p.x == -1 } }
  twostate lemma L(t: T, d: D) requires t == d ensures t.f() { assert P(-1).x == -1; } // error, in B3
}
module B3 refines A3 {
  datatype P ... { invariant x >= 0 }
  twostate lemma Bad(d: D) ensures false { L(d, d); assert d.f(); var p: P :| p.x == -1; }
}

// an override in a newtype, through another trait
module A4 {
  datatype P = P(x: int)
  trait T { ghost predicate f() }
  trait U extends T { }
  newtype D extends U = n: int | 0 <= n { ghost predicate f() { exists p: P :: p.x == -1 } }
  lemma L(t: T) requires t is D ensures t.f() { assert P(-1).x == -1; var d := t as D; } // error, in B4
}
module B4 refines A4 {
  datatype P ... { invariant x >= 0 }
  lemma Bad() ensures false { var d: D := 0; var t: T := d; L(t); assert d.f(); var p: P :| p.x == -1; }
}

// an override in an imported module, which calls a function that has an override in this module
module I5 {
  trait U { ghost predicate g() }
  trait T { ghost predicate f() }
  datatype D extends T = D(u: U) { ghost predicate f() { u.g() } }
}
module A5 {
  import opened I5
  datatype P = P(x: int)
  datatype E extends U = E { ghost predicate g() { exists p: P :: p.x == -1 } }
  lemma L(t: T, u: U) requires t is D && u is E && (t as D).u == u ensures t.f() { // error, in B5
    assert P(-1).x == -1; var e := u as E; var d := t as D;
  }
}
module B5 refines A5 {
  datatype P ... { invariant x >= 0 }
}

// a type parameter of the class of the override, which is not one of the trait
module A6 {
  datatype P = P(x: int)
  trait T extends object { ghost predicate f() }
  class D<X(!new)> extends T { constructor() { } ghost predicate f() { exists s: seq<X> :: |s| == 2 && s[0] != s[1] } }
  lemma L(t: T, d: D<P>) requires t == d ensures t.f() {                          // error, in B6
    var s: seq<raw P> := [P(0), P(1)]; assert |s| == 2 && s[0] != s[1];
  }
}
module B6 refines A6 {
  datatype P ... { invariant x == 0 }
  lemma Bad(d: D<P>) ensures false { L(d, d); assert d.f(); var s: seq<P> :| |s| == 2 && s[0] != s[1]; }
}

// a type argument of the trait, in the check of the override of a function and of a lemma
module A7 {
  datatype P = P(x: int)
  trait T<Y(!new)> {
    ghost predicate f() ensures f() ==> exists s: seq<Y> :: |s| == 2 && s[0] != s[1]
    lemma m() ensures exists s: seq<Y> :: |s| == 2 && s[0] != s[1]
  }
  datatype D extends T<P> = D {
    ghost predicate f() ensures var s: seq<raw P> := [P(0), P(1)]; |s| == 2 && s[0] != s[1] { true } // error, in B7
    lemma m() ensures var s: seq<raw P> := [P(0), P(1)]; |s| == 2 && s[0] != s[1] { } // error, in B7
  }
}
module B7 refines A7 {
  datatype P ... { invariant x == 0 }
  lemma Bad() ensures false { var t: T<P> := D; t.m(); var s: seq<P> :| |s| == 2 && s[0] != s[1]; }
  lemma Bad'() ensures false { var d := D; var t: T<P> := d; assert d.f(); assert t.f(); var s: seq<P> :| |s| == 2 && s[0] != s[1]; }
}

// an override of a greatest predicate, and its prefix predicate
module A8 {
  datatype P = P(x: int)
  trait T { greatest predicate G() }
  datatype D extends T = D { greatest predicate G() { exists p: P :: p.x == -1 } }
  lemma L(t: T) requires t is D ensures t.G() { assert P(-1).x == -1; var d := t as D; } // error, in B8
  lemma Prefix(t: T) requires t is D ensures t.G#[1]() { assert P(-1).x == -1; var d := t as D; assert t.G(); } // error, in B8
}
module B8 refines A8 {
  datatype P ... { invariant x >= 0 }
  lemma Bad() ensures false { var d: T := D; L(d); assert (d as D).G(); var p: P :| p.x == -1; }
}

// a trait whose values include those of a type with an invariant that uses the type
module A9 {
  datatype P = P(x: int)
  trait T { }
  ghost predicate Q() { exists p: P :: p.x == -1 }
  datatype D extends T = D(n: int) { invariant n == 0 ==> Q() ghost witness D(1) }
  lemma L(r: raw D) ensures r is T { assert P(-1).x == -1; }                      // error, in B9
}
module B9 refines A9 {
  datatype P ... { invariant x >= 0 }
  lemma Bad() ensures false { var r: raw D := D(0); L(r); var d: D := r as D; var p: P :| p.x == -1; }
}

// a trait whose values include those of a type with an added invariant, in an imported module
abstract module I10 {
  trait T { }
  datatype D extends T = D(x: int)
}
module J10 refines I10 {
  datatype D ... { invariant x >= 0 }
}
abstract module A10 {
  import I : I10
  lemma L(r: raw I.D) ensures r is I.T { }                                        // error, in B10
}
module B10 refines A10 {
  import I = J10
  lemma Bad() ensures false { var r: raw I.D := I.D(-1); L(r); var d: I.D := r; }
}

// Nothing here depends on which values P has: B11 does not verify the inherited proofs again.
module A11 {
  datatype P = P(x: int)
  trait T<Y> { ghost predicate f() ensures f() ghost function g(p: P): int }
  datatype D<Y> extends T<Y> = D { ghost predicate f() ensures f() { true } ghost function g(p: P): int { p.x } }
  datatype E extends T<int> = E(p: P) { ghost predicate f() ensures f() { 0 <= 0 } ghost function g(p: P): int { 2 } }
  lemma L(t: T<int>, p: P) requires t is D<int> ensures t.f() && t.g(p) == p.x { var d := t as D<int>; }
  lemma M(t: T<int>, p: P) requires t is E ensures t.f() && t.g(p) == 2 { var e := t as E; }
}
module B11 refines A11 {
  datatype P ... { invariant x >= 0 }
}
