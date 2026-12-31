// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Members as function values, and calls of members that a class inherits

module P1 {
  class C { constructor() {} function H<U>(u: U): (int, U) { (3, u) } }
  method RunAll() { var c := new C(); var h := c.H<bool>; print h(true), "\n"; }
}

module P2 {
  class C { const n: int constructor() { n := 3; } function H<U>(u: U): (int, U) { (n, u) } function E<U>(k: int): seq<U> { [] } static function S<U>(u: U, v: int): (U, int) { (u, v) } }
  datatype D<T> = D(t: T) { function P<U>(u: U): (T, U) { (t, u) } static function Q<U>(t: T, u: U): (T, U) { (t, u) } function R(t: T): T { t } }
  trait Tr { function F(x: int, b: bool): int { if b then x else 0 } }
  class CT extends Tr { constructor() {} }
  newtype N = x: int | 0 <= x < 100 { function Plus(b: bool, z: int): int { if b then this as int + z else 0 } }
  function Top<U>(u: U, n: nat): (U, nat) { (u, n) }
  method RunAll() {
    var c := new C(); var h := c.H<bool>; print h(true), "\n"; var h2 := c.H<string>; print h2("s").0, h2("s").1, "\n";
    var e := c.E<int>; print e(1), "\n"; var s := C.S<char>; print s('c', 1), "\n";
    var d := D(true); var p := d.P<int>; print p(3), "\n"; var q := D<bool>.Q<char>; print q(false, 'q'), "\n"; var r := d.R; print r(true), "\n";
    var t := new CT(); var f := t.F; print f(4, true), "\n"; var tr: Tr := t; var g := tr.F; print g(5, true), "\n";
    var n: N := 7; var m := n.Plus; print m(true, 2), "\n"; var u := Top<bool>; print u(true, 2), "\n";
  }
}

module P3 {
  trait G<X> { method Swap(z: X) { print z, "\n"; } }
  class D extends G<bool> { constructor() {} method M() { Swap(false); } }
  method RunAll() { var d := new D(); d.M(); d.Swap(true); }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
}
