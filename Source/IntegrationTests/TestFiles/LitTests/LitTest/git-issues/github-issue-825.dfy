// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --legacy-newtype-trait-boxes "%s" > "%t.legacy"
// RUN: %diff "%s.legacy.expect" "%t.legacy"

// Under --general-traits=full, the override axioms of two newtypes met on one trait value, and proved false,
// https://github.com/erniecohen/dafny/issues/825. See github-issue-825-dispatch.dfy for what is proved.

module Reported {
  trait Tr {
    function f(): int
    function g(): int { f() + 1 }
  }
  newtype Pos extends Tr = x: int | x > 0 witness 1 { function f(): int { 1 } }
  newtype Any extends Tr = int { function f(): int { 2 } }

  // The first program of the issue: the compiled program prints 3232
  method Dispatch() {
    var a: Any := 5;
    var p: Pos := 5;
    var t: Tr := a;
    var u: Tr := p;
    assert t.g() == a.g() == u.g() == p.g(); // error
  }

  // The second program of the issue
  lemma False()
    ensures false // error
  {
    var a: Any := 5;
    var p: Pos := 5;
    assert a.f() == 2 && p.f() == 1;
  }

  // All of the facts that the positive test uses, about both newtypes, do not prove false
  lemma Vacuity() {
    var a: Any := 5;
    var p: Pos := 5;
    var t: Tr := a;
    var u: Tr := p;
    var s: seq<Tr> := [t, u];
    assert t.g() == a.g() == 3 && u.g() == p.g() == 2;
    assert t is Any && u is Pos && t as Any == a && u as Pos == p && t != u;
    assert s[0].f() == 2 && s[1].f() == 1 && {t, u} != {t};
    assert false; // error
  }
}

// If the overrides agree, that is still proved, without a contradiction
module EqualOverrides {
  trait Tr {
    function f(): int
    function g(): int { f() + 1 }
  }
  newtype Pos extends Tr = x: int | x > 0 witness 1 { function f(): int { 2 } }
  newtype Any extends Tr = int { function f(): int { 2 } }

  lemma Equal(p: Pos, a: Any, t: Tr, u: Tr)
    requires t == p && u == a
    ensures t.g() == u.g() == 3
  {
  }

  lemma Vacuity(p: Pos, a: Any, t: Tr, u: Tr)
    requires t == p && u == a && p as int == a as int
  {
    assert t.g() == u.g() == 3;
    assert false; // error
  }
}

module Conversions {
  trait Tr { }
  newtype Pos extends Tr = x: int | x > 0 witness 1
  newtype Any extends Tr = int

  method Trait(t: Tr) {
    var p := t as Pos; // error: t may be a value of another type
  }

  method Crossed() {
    var a: Any := 5;
    var t: Tr := a;
    var p := t as Pos; // error: t is an Any
  }

  method Parameter<T extends Tr>(t: T) {
    var a := (t as Tr) as Any; // error: T may be Pos
  }

  method Small(t: Tr)
    requires t is Any
  {
    var a := t as Any;
    var p := a as int as Pos; // error: a may be negative
  }

  method Elements(s: seq<Tr>)
    requires |s| == 2 && s[0] is Pos && s[1] is Any
  {
    assert s[0] != s[1];
    var p := s[0] as Pos;
    assert p as int > 0;
    var a := s[1] as Pos; // error
  }
}

// The representation of a value of Wrap<T> is a box
module Wrappers {
  trait Tr<T> { function f(): int }
  newtype Wrap<T> extends Tr<T> = t: T | true witness * { function f(): int { 1 } }
  newtype Cover<T> extends Tr<T> = t: T | true witness * { function f(): int { 2 } }

  lemma Test<T>(x: T, y: int) {
    var w := x as Wrap<T>;
    var c := x as Cover<T>;
    var t: Tr<T> := w;
    var u: Tr<T> := c;
    assert t is Wrap<T> && u is Cover<T> && t != u;
    assert t.f() == 1 && u.f() == 2;
    assert w as T == x && c as T == x;
    var i := y as Wrap<int>;
    assert i as int == y && (i as Tr<int>) is Wrap<int> && (i as Tr<int>).f() == 1;
    assert false; // error
  }

  // A newtype with a type parameter whose representation is not a box
  newtype Bag<T> extends Tr<T> = seq<T> { function f(): int { 4 } }

  method Parameterized() {
    var w: Bag<int> := [5, 6];
    var t: Tr<int> := w;
    assert t is Bag<int> && t as Bag<int> == w && t.f() == 4 && |w| == 2;
    assert !(t is Wrap<int>);
    assert false; // error
  }
}

module MoreUses {
  trait Tr { function f(): int }
  newtype Pos extends Tr = x: int | x > 0 witness 1 { function f(): int { 1 } }
  newtype Any extends Tr = int { function f(): int { 2 } }

  // A newtype based on a newtype that extends a trait
  newtype Other = x: Any | x < 100

  // Both newtypes extend a trait
  trait Second { function h(): int }
  newtype Twice extends Second = x: Any | x < 100 { function h(): int { 7 } }

  method NewtypesOfNewtypes() {
    var o: Other := 5;
    var a := o as Any;
    var t: Tr := a;
    var w: Twice := 5;
    var s: Second := w;
    var b := w as Any;
    assert t.f() == 2 && s.h() == 7 && w.h() == 7 && b == a && (b as Tr).f() == 2;
    assert s is Twice && s as Twice == w;
    var others: seq<Other> := [o, 6];
    var twices: set<Twice> := {w, 6};
    assert others[0] == 5 && others[1] == 6 && w in twices && 6 in twices;
    assert false; // error
  }

  datatype Cell<T> = Cell(value: T)

  method ImplicitConversions(p: Pos, a: Any) {
    var c: Cell<Tr> := Cell<Tr>.Cell(p);
    assert c.value == p && c.value is Pos && c.value.f() == 1;
    var up: Pos -> Tr := (x: Pos) => x;
    assert up(p) == p as Tr && up(p).f() == 1;
    var f: Tr -> int := (x: Tr) => x.f();
    assert a.f() == 2 && p.f() == 1 && f(a) == 2 && f(p) == 1;
    var arr := new Tr[2](i => a);
    arr[1] := p;
    assert arr[0] == a && arr[1] == p && arr[0] != arr[1];
    assert arr[0].f() == 2 && arr[1].f() == 1;
    assert false; // error
  }
}
