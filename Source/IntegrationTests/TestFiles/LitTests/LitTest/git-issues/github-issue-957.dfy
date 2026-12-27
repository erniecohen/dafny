// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The parameter "this" of a member of a generic newtype over its type parameter is a box. A receiver whose type
// argument isn't a box was passed as it is, which is a type error in Boogie,
// https://github.com/erniecohen/dafny/issues/957.

module Reported {
  newtype W<T> = t: T | true witness * {
    function g(): int { 1 }
  }

  method M(x: W<int>) {
    assert x.g() == 1;
  }

  method Wrong(x: W<int>) {
    assert x.g() == 2; // error
  }
}

module Members {
  newtype W<T> = t: T | true witness * {
    const c: int := 7
    function id(): T { this as T }
    function same(w: W<T>): (r: W<T>) ensures r == this { this }
    predicate p()
    least predicate l() { p() }
    twostate function two(): int { 2 }
    opaque function secret(): int { 3 }
    function up(n: nat): nat { if n == 0 then 0 else 1 + up(n - 1) }
    static function s(): int { 4 }
    lemma L() requires p() ensures p() && id() == this as T { }
    method R() returns (r: T) ensures r == id() { r := this as T; }
    function byMethod(): int { 5 } by method { return 5; }
  }

  method Calls(x: W<int>, s: W<seq<int>>, b: W<bool>, o: W<real>, w: W<W<int>>) {
    assert x.c == s.c == b.c == o.c == w.c == 7;
    assert x.id() == x as int && s.id() == s as seq<int> && b.id() == b as bool && o.id() == o as real;
    assert w.id() == w as W<int> && w.id().id() == (w as W<int>) as int;
    assert x.same(x) == x;
    assert x.two() + s.two() == 4;
    assert x.up(1) == 1 && s.up(2) == 2;
    assert W<int>.s() == 4;
    assert x.byMethod() == 5;
    reveal W<int>.secret();
    assert x.secret() == 3;
    var r := x.R();
    assert r == x as int;
    var f := x.up;
    assert f(0) == 0;
  }

  method Quantifiers(x: W<int>, xs: set<W<int>>) requires x in xs {
    if forall y | y in xs :: y.p() {
      assert x.p();
      x.L();
      forall y | y in xs { y.L(); }
    }
    assert forall y | y in xs :: y.id() == y as int;
  }

  method Param<T>(x: W<T>) {
    assert x.c == 7 && x.id() == x as T;
  }

  method WrongConst(x: W<int>) {
    assert x.c == 8; // error
  }

  method WrongPrecondition(x: W<int>, y: W<int>) requires x.p() {
    y.L(); // error
  }

  method WrongResult(x: W<seq<int>>) {
    var r := x.R();
    assert r == []; // error
  }

  method Vacuity(x: W<int>, s: W<seq<int>>, w: W<W<int>>) requires x.p() {
    x.L();
    var r := s.R();
    assert x.id() == x as int && w.id().id() == (w as W<int>) as int && s.secret() == s.secret();
    assert false; // error
  }
}

module Overrides {
  trait Tr<T> {
    function f(): int
    function twice(): int { 2 * f() }
    lemma L() ensures f() >= 0
    method Print() returns (r: int) ensures r == f()
  }

  newtype W<T> extends Tr<T> = t: T | true witness * {
    function f(): int { 1 }
    lemma L() { }
    method Print() returns (r: int) ensures r == 1 { r := 1; }
  }

  newtype V<T> extends Tr<T> = t: T | true witness * {
    function f(): int { 2 }
    lemma L() { }
    method Print() returns (r: int) ensures r == 2 { r := 2; }
  }

  method Calls(x: W<int>, v: V<int>) {
    assert x.f() == 1 && v.f() == 2;
    x.L();
    var r := x.Print();
    assert r == 1;
  }

  // The box of the receiver has the tag of its newtype, so that the overrides of W and V don't meet on one value
  method Vacuity(x: W<int>, v: V<int>) requires x as int == v as int {
    var t: Tr<int>, u: Tr<int> := x, v;
    assert x.f() == 1 && v.f() == 2 && x.twice() == t.twice() && v.twice() == u.twice();
    assert false; // error
  }

  method Wrong(x: W<int>, v: V<int>) {
    assert x.f() == v.f(); // error
  }
}
