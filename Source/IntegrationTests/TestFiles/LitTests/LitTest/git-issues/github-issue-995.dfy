// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full "%s" > "%t.full"
// RUN: %diff "%s.expect" "%t.full"

// A datatype value used as a value of a trait, and a value used as one of a type parameter, were not boxed in the places
// below, and the verifier crashed, https://github.com/erniecohen/dafny/issues/995. The wrong claims must still fail.

module Reported1 {
  trait T {}
  datatype D extends T = D(f: int)
  ghost predicate P() { var t: T :| t == D(0); true }
}

module Reported2 {
  type S = x: int | x > 2 witness 3
  ghost predicate Some<T(!new,00)>()
    ensures exists t: T {:trigger Id(t)} :: Id(t) == t
  {
    var t: T :| true;
    assert Id(t) == t;
    true
  }
  ghost function Id<T>(t: T): T { t }
  ghost predicate P() {
    assert Some<S>();
    false
  }
}

module Reported3 {
  trait T {}
  datatype D extends T = D
  const d: T := D
}

module Constants {
  trait T {}
  datatype D extends T = D(f: int)
  const c: T := D(0)
  trait U extends object {
    const d: T := D(1)
  }

  method Test(u: U) {
    assert c == D(0) && u.d == D(1);
    assert c is D && (c as D).f == 0;
  }
  method WrongValue() {
    assert c == D(1); // error
  }
  method WrongField(u: U) {
    assert u.d == D(0); // error
  }

  type NotD = t: T | !(t is D) witness *
  const n: NotD := D(0) // error
}

module SuchThat {
  trait T {}
  datatype D extends T = D(f: int)
  datatype E extends T = E(f: int)

  lemma Test(x: T) {
    var t: T :| t == D(0);
    assert t is D && t != D(1);
    var u: T :| u in {D(1), D(2)};
    assert u == D(1) || u == D(2);
    var v: T, w: D :| v == w && w == D(3);
    assert v == D(3);
    var z: T, y: D :| y == z && z == D(4);
    assert y == D(4);
  }
  lemma TwoValues() {
    var t: T :| t == D(0) && t == D(1); // error
  }
  lemma WrongConstructor() {
    var t: T :| t == D(0) && t is E; // error
  }
  // The guess for d is x, a value of the trait
  lemma NotOfTheType(x: T) {
    var d: D :| x == d; // error
  }
  lemma OfTheType(x: T)
    requires x is D
  {
    var d: D :| x == d;
    assert d == x as D;
  }
  lemma WrongResult() {
    var t: T :| t in {D(0), D(1)};
    assert t == D(0); // error
  }
}

module Membership {
  trait T {}
  datatype D extends T = D(f: int)

  lemma Sets(x: T, y: T)
    requires x in {D(0), D(1)} && y !in {D(0)}
  {
    assert x == D(0) || x == D(1);
    assert y != D(0);
    assert D(0) in {y, D(0)};
    assert forall t: T :: t in {D(0)} ==> t is D;
  }
  lemma WrongSet(x: T)
    requires x in {D(0), D(1)}
  {
    assert x == D(0); // error
  }
  lemma WrongSetElement(x: T) {
    assert D(0) in {x, D(1)}; // error
  }
  lemma Multisets(x: T)
    requires x in multiset{D(0)}
  {
    assert x == D(0);
    assert D(0) in multiset{x, D(1)};
  }
  lemma WrongMultiset(x: T) {
    assert D(0) in multiset{x, D(1)}; // error
  }

  lemma Comprehensions(x: T, y: T, d: D)
    requires x in iset d: D | d.f > 0
  {
    assert x is D && (x as D).f > 0;
    assert D(0) in iset t: T | t == D(0);
    assert d in iset t: T | t == d || t == y;
  }
  lemma WrongComprehension(x: T)
    requires x is D
  {
    assert x in iset d: D | d.f > 0; // error
  }
  // Every value of D is in the set, but x need not be one
  lemma WrongTypeInComprehension(x: T) {
    assert x in iset d: D | true; // error
  }
}

module Collections {
  trait T {}
  datatype D extends T = D(f: int)

  lemma Maps(m: map<T, T>, n: imap<T, T>) {
    var a := m[D(0) := D(1)];
    var b := n[D(0) := D(1)];
    var c: map<T, T> := map[D(0) := D(1)];
    assert a[D(0)] == b[D(0)] == c[D(0)] == D(1);
  }
  lemma WrongValue(m: map<T, T>) {
    assert m[D(0) := D(1)][D(0)] == D(0); // error
  }
  lemma WrongKey(m: map<T, T>) {
    var a := m[D(0) := D(1)];
    var v := a[D(1)]; // error
  }
  lemma Multisets(m: multiset<T>) {
    var n := m[D(0) := 3];
    assert n[D(0)] == 3 && n[D(1)] == m[D(1)];
  }
  lemma WrongMultiplicity(m: multiset<T>) {
    assert m[D(0) := 3][D(1)] == 3; // error
  }
}

module Defaults {
  trait T {}
  datatype D extends T = D(f: int)
  function F(t: T := D(0)): T { t }
  function G(d: D := D(1), t: T := d): T { t }
  datatype K = K(t: T := D(2), u: T)
  method M(t: T := D(3)) returns (r: T) ensures r == t { r := t; }

  method Test(x: T) {
    assert F() == D(0) && G() == D(1) && G(D(5)) == D(5) && K(u := x).t == D(2);
    var r := M();
    assert r == D(3);
  }
  method WrongFunction() {
    assert F() == D(1); // error
  }
  method WrongMethod() {
    var r := M();
    assert r == D(0); // error
  }
}

module OutParameters {
  trait T {}
  datatype D extends T = D(f: int)
  method M() returns (d: D) ensures d == D(0) { d := D(0); }
  method G<X>(x: X) returns (y: X) ensures y == x { y := x; }
  class C { var t: T constructor (x: T) { t := x; } }

  method Test(a: array<T>, c: C)
    requires a.Length > 0
    modifies a, c
  {
    var t: T := M();
    assert t == D(0);
    var u: T := G<D>(D(1));
    assert u == D(1);
    a[0] := M();
    c.t := G<D>(D(1));
    assert a[0] == D(0) && c.t == D(1);
  }
  method Wrong() {
    var t: T := M();
    assert t == D(1); // error
  }
  method WrongGeneric() {
    var t: T := G<D>(D(1));
    assert t == D(0); // error
  }

  type NotD = t: T | !(t is D) witness *
  method NotOfTheSubsetType() {
    var t: NotD := M(); // error
  }
}

// Inlining a function body replaces its type parameters, also in the types of the variables of a let-such-that expression
module TypeParameters {
  ghost predicate Bound<T(!new)>(x: T) { var y := x; var t: T :| t == y; t == x }
  ghost predicate Same<T(!new)>(x: T, y: T) { var t: T, u: T :| t == x && u == y; t == u }
  ghost predicate Chosen<T(!new,00)>(x: T) { var t: T :| true; t == x }

  lemma Test(i: int, r: real) {
    assert Bound(i) && Bound(r) && Bound((i, r));
    assert Same(i, i) && !Same(1, 2);
  }
  lemma WrongSame(i: int, j: int) {
    assert Same(i, j); // error
  }
  lemma WrongBound(i: int) {
    assert !Bound(i); // error
  }
  lemma WrongChosen(i: int) {
    assert Chosen(i); // error
  }
}

// The specification of a member of a generic trait is instantiated where the member is overridden
module Overrides {
  trait Tr<X(!new)> {
    ghost predicate F(x: X, y: X)
      ensures F(x, y) <==> var t: X :| t == x; t == y
    method N(x: X) returns (z: X)
      ensures var t: X :| t == x; t == z
  }
  class C extends Tr<int> {
    ghost predicate F(x: int, y: int)
      ensures F(x, y) <==> var t: int :| t == x; t == y
    { x == y }
    method N(x: int) returns (z: int)
      ensures z == x
    { z := x; }
  }
  class Wrong extends Tr<int> {
    ghost predicate F(x: int, y: int) { true } // error
    method N(x: int) returns (z: int) { z := x + 1; } // error
  }
}
