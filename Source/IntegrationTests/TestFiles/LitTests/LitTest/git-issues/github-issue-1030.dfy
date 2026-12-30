// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full --extended-newtype-bases

// Regression (https://github.com/erniecohen/dafny/issues/1030): no backend compiled a generic newtype with a member of a trait that needs
// the type descriptor of a type parameter of the newtype.

trait G<X(0)> {
  method Mk() returns (x: X) { x := *; }
  method Arr(n: nat) returns (a: array<X>) { a := new X[n]; }
  method Pair<Y(0)>() returns (x: X, y: Y) { x := *; y := *; }
  function V(): int { 7 }
  method Ov() returns (x: X)
}
newtype N<X(0)> extends G<X> = x: int | 0 <= x < 100 { method Ov() returns (x: X) { x := *; var y: X := *; print "Ov ", y, " "; var g := (this as int / 2) as N<X> as G<X>; x := g.Mk(); } }
trait G2<X(0)> extends G<X> { method Two() returns (x: X, y: X) { x := Mk(); y := *; } }
newtype N2<X(0)> extends G2<X> = s: seq<X> | |s| < 9 { method Ov() returns (x: X) { x := *; print |this|, " "; } }
newtype M<Y(0)> = n: N<Y> | n < 50
newtype K = m: M<bool> | m < 20
trait G4<A, X(0)> { method Mk4(a: A) returns (x: X, b: A) { x := *; b := a; } }
newtype N4<Z, X(0)> extends G4<Z, X> = s: map<Z, bool> | |s| < 9
datatype Dt<T> = Dt(t: T)
method Use<X(0)>(g: G<X>) { var x := g.Mk(); print x, " "; var a := g.Arr(2); print a.Length, " "; var p, q := g.Pair<int>(); print p, q, " "; x := g.Ov(); print x, "\n"; }
method Gen<T(0)>(n: N<T>, m: N2<T>) { var t := n.Mk(); print t, " "; Use(n); Use(m); var g: G<T> := n; Use(g); var b := g is N<T>; }
method Bounded<T extends G<bool>>(t: T) { var x := (t as G<bool>).Mk(); print x, "\n"; }
method Main() {
  Members.Test();
  var n: N<bool> := 3; var b := n.Mk(); print b, "\n"; Use(n);
  var s: N<seq<int>> := 4; Use(s); Gen(s, [[1, 2]]); Gen(n, [true]);
  var n2: N2<char> := ['a', 'b']; var c, d := n2.Two(); print c, d, " "; d := n2.Mk(); print d, " "; Use(n2);
  var m: M<bool> := 5; b := m.Mk(); print b, " "; b := m.Ov(); print b, "\n"; var k: K := 6; b := k.Mk(); print b, " "; b := k.Ov(); print b, "\n";
  var g: G<bool> := n; print g, " ", g.V(), "\n"; if g is N<bool> { print g as N<bool>, "\n"; }
  var gs: seq<G<bool>> := [n, n]; Use(gs[1]); Bounded(n);
  var dd: Dt<N<bool>> := Dt(n); Use(dd.t);
  var n4: N4<int, char> := map[4 := true]; var x4, a4 := n4.Mk4(7); print x4, a4, "\n"; var g4: G4<int, char> := n4; x4, a4 := g4.Mk4(8); print x4, a4, "\n";
  var nn: N<N<bool>> := 7; Use(nn);
}

module Members {
  module Lib { trait T<X(0)> { function Seq(n: nat): (r: seq<X>) { [] } by method { var a := new X[n]; r := []; } const c: int := 5
      method Cell() returns (c: Cell<X>) { c := new Cell<X>(); } method Loop(n: nat) returns (x: X) decreases n { if n == 0 { x := *; } else { x := Loop(n - 1); } }
      method Lam() returns (f: () ~> X) { var x: X := *; f := () => x; } }
    class Cell<X(0)> { var v: X constructor() { v := *; } } }
  import opened Lib
  newtype C<X(0)> extends T<X> = c: char | c < 'z'
  newtype R<X(0)> extends T<X> = r: real | r < 9.0
  newtype B<X(0)> extends T<X> = b: bv8 | true
  newtype I64<X(0)> extends T<X> = i: int | -100 <= i < 0x1_0000_0000 witness 1
  newtype Z<X(0)> extends T<X> = i: int | true
  newtype St<X(0)> extends T<X> = s: set<X> | true
  trait Ab<X(0)> { method W() returns (x: X)  function Q(): (r: int)  function Q2(): (r: int) }
  newtype O<X(0)> extends Ab<X> = i: int | i < 1000 {
    method W() returns (x: X) { x := *; var y := Rec(3); }
    method Rec(n: nat) returns (x: X) { if n == 0 { x := *; } else { x := Rec(n - 1); } }
    function Q(): (r: int) { this as int } by method { var a: X := *; r := this as int; }
    function Q2(): (r: int) { Q() + Own() }
    function Own(): (r: int) { 1 } by method { var a: X := *; r := 1; }
  }
  class K<A(0)> { method Go(z: Z<A>, o: O<seq<A>>) { var t: T<A> := z; Show(t); Show(z); var a: Ab<seq<A>> := o; var w := a.W(); print w, a.Q(), a.Q2(), o.Q(), o.Q2(), "\n"; w := o.W(); print w, "\n"; } }
  datatype D<A(0)> = D(z: Z<A>) { method Go() { var t: T<A> := z; Show(t); var c := z.Cell(); print c.v, "\n"; } }
  method Show<X(0)>(t: T<X>) { var s := t.Seq(2); var c := t.Cell(); var l := t.Loop(3); var f := t.Lam(); print |s|, c.v, l, t.c, "\n"; }
  method Test() {
    var c: C<bool> := 'a'; var r: R<int> := 1.5; var b: B<seq<bool>> := 3; var i: I64<char> := -3; var z: Z<real> := 12; var s: St<bool> := {true};
    Show(c); Show(r); Show(b); Show(i); Show(z); Show(s); print c.Seq(1), r.c, b.c, "\n"; var cl := i.Cell(); print cl.v, "\n";
    var k := new K<real>; k.Go(z, 9); D(z).Go(); D(z as Z<real>).Go();
    var g: T<bool> := c; print g is C<bool>, "\n"; if g is C<bool> { var e := (g as C<bool>).Cell(); print e.v, "\n"; }
    var fs: seq<T<bool>> := [c, s]; Show(fs[1]); var arr := new T<bool>[2](_ => c); Show(arr[0]);
    var fn: C<bool> -> T<bool> := (x: C<bool>) => x; Show(fn(c)); var m: map<int, T<bool>> := map[1 := c]; Show(m[1]);
    var q := c.Seq; print q(1), "\n";
  }
}
