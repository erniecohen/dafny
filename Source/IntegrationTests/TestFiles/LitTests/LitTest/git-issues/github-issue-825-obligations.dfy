// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --member-invariants --consistent-obligation-checks "%s" > "%t.consistent"
// RUN: %diff "%s.consistent.expect" "%t.consistent"

// Checks and facts about newtypes that extend traits, https://github.com/erniecohen/dafny/issues/825

trait Tr { function f(): int }
trait Second { function h(): int }
newtype Pos extends Tr = x: int | x > 0 witness 1 {
  function f(): int { 1 }
  const c: nat
}
newtype Any extends Tr = int {
  function f(): int { 2 }
  const c: nat
  ghost const d: Pos
}
newtype Twice extends Second = x: Any | x < 100 { function h(): int { 7 } }
type Big = x: Any | (x as Tr).f() == 2 && x > 3 witness 4

newtype Short extends Tr = seq<int> { function f(): int { 5 } }
newtype Other extends Tr = seq<int> { function f(): int { 6 } }
type Long = q: Short | |q| > 1 witness [1, 2]

trait Of<T> { function g(): int }
newtype Wrap<T> extends Of<T> = t: T | true witness * { function g(): int { 1 } }
newtype Cover<T> extends Of<T> = t: T | true witness * { function g(): int { 2 } }
type Constrained<T> = w: Wrap<T> | (w as Of<T>).g() == 1 witness *

// From a trait to a newtype, and to a subset type over a newtype

method FromTrait(t: Tr, u: Tr)
  requires t is Any && u is Big
{
  var a := t as Any;
  var b := u as Big;
  assert a as Tr == t && b as Tr == u && u as Any > 3;
}

method FromPosToBig(t: Tr)
  requires t is Pos && t as Pos > 5
{
  var b := t as Big; // error: t is a Pos
}

method FromPosToAny(t: Tr)
  requires t is Pos && t as Pos > 5
{
  var b := t as Any; // error: t is a Pos
}

method FromGenericTrait<T>(x: Of<T>)
  requires x is Wrap<T>
{
  var s := x as Constrained<T>;
  assert s as Of<T> == x;
}

method FromOtherGenericNewtype<T>(x: Of<T>)
  requires x is Cover<T>
{
  var s := x as Constrained<T>; // error: x is a Cover<T>
}

method IntToBig(i: int, o: ORDINAL)
  requires i > 5 && o.IsNat && o.Offset == 3
{
  var b := i as Big;
  var c: Big := (o + 1) as Big;
  assert b as int == i && c == 4 && o as Any == 3;
}

// A type test between newtypes is about the value, not about its newtype

method Tests<T>(x: T, w: Wrap<T>, q: Other, a: Any)
  requires |q| > 2
{
  assert x is Wrap<T> && w is T;
  assert q is Short && q is Long;
  assert a > 0 ==> a is Pos;
  assert a < 100 ==> a is Twice;
  var l := q as Long;
  assert (l as Tr).f() == 5 && (q as Tr).f() == 6;
}

method FailingTest(a: Any) {
  assert a is Pos; // error
}

// Fields of a newtype, and allocation

method Fields(a: Any, p: Pos) {
  assert a.c >= 0 && p.c >= 0;
  assert a.d as int > 0 && (a.d as Tr).f() == 1;
}

class C { }
newtype References extends Tr = seq<C> { function f(): int { 3 } }

method Allocated(r: References) {
  var t: Tr := r;
  var c := new C;
  assert allocated(t) && allocated(r);
  assert forall i | 0 <= i < |r| :: r[i] != c;
}

// Applications of functions

method Applications(f: Pos --> int, p: Pos)
  requires f.requires(p) && f(p) == 3
{
  var y := f(p);
  assert y == 3;
}

ghost opaque predicate Hidden(f: Pos --> int, p: Pos) {
  f.requires(p)
}

ghost function Value(f: Pos --> int, p: Pos): int
  requires Hidden(f, p)
{
  reveal Hidden();
  f(p)
}

lemma Known(f: Pos --> int, p: Pos)
  requires Hidden(f, p)
{
  var v := Value(f, p);
  assert f.requires(p); // from the definition of Value
}

method Lambdas(p: Pos, a: Any) {
  var f := (x: Tr) requires x is Pos => 1;
  var g := (x: Tr) requires x is Any => 2;
  assert (p as Tr) is Pos && (a as Tr) is Any;
  assert f(p) == 1 && g(a) == 2;
  assert p as int == a as int ==> false; // error
}

// Member invariants of a newtype that is based on a newtype that extends a trait

module Invariants {
  trait Tr { }
  trait Of<T> { }
  newtype Any extends Tr = int
  newtype Large extends Tr = Any {
    invariant this as int > 3
    witness 4
  }

  ghost predicate Good<T>(t: T)
  newtype Wrap<T> extends Of<T> = t: T | true witness *
  newtype GoodWrap<T> extends Of<T> = Wrap<T> { // error: no witness
    invariant Good(this as Wrap<T> as T)
  }

  method FromParameter<T(!new)>(x: T)
    requires Good(x)
  {
    var w := x as GoodWrap<T>;
    assert Good(x);
  }

  method FromParameterWrong<T(!new)>(x: T) {
    var w := x as GoodWrap<T>; // error
  }

  method FromTrait(t: Tr, a: Any)
    requires t is Large && a > 5
  {
    var l := t as Large;
    assert l as int > 3;
    var m := a as Large;
  }

  method FromTraitWrong(t: Tr)
    requires t is Any
  {
    var l := t as Large; // error
  }
}
