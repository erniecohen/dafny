// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=false --general-newtypes=false --general-traits=legacy

// Compiled type tests check the constraint of a subset type over a class or trait. The compilers used to test only for the
// class or trait, so an "is" that was proved to be false printed "true".

trait T { const k: int }
trait U extends T { }
class C extends U {
  const x: int
  constructor(x: int, k: int) ensures this.x == x && this.k == k { this.x := x; this.k := k; }
}
class Other extends T {
  constructor() ensures k == 5 { k := 5; }
}

function Half(n: int): int { n / 2 }
predicate Even(n: int) { Half(n) * 2 == n }

type SC = c: C | c.x > 0 witness *
type SSC = c: SC | 100 / c.x > 9 witness *             // well defined only because of the constraint of SC
type SE = c: C | Even(c.x) witness *
predicate Differ(a: int, b: int) { a != b }
type SQ = c: C | forall i | 0 <= i < 3 :: Differ(c.x, i) witness *
type NC = c: C? | c == null || c.x > 0
type NN = c: C? | c != null && c.x > 0 witness *
type ST = t: T | t.k > 0 witness *
type STQ = t: T? | t == null || t.k > 0
type SA = a: array<int> | a.Length > 1 witness *
type SO = o: object | o is T && (o as T).k > 1 witness *
function XOf(t: T): int { if t is C then (t as C).x else 0 }
type STC = t: ST | XOf(t) > 0 witness *

method Classes() {
  var pos := new C(4, 1);
  var zero := new C(0, 1);
  var big := new C(1000, 0);
  var neg := new C(-3, 0);
  assert pos is SC && !(zero is SC) && big is SC && !(neg is SC);
  print pos is SC, " ", zero is SC, " ", big is SC, " ", neg is SC, "\n"; // true false true false
  assert 100 / pos.x == 25 && 100 / big.x == 0;
  assert pos is SSC && !(zero is SSC) && !(big is SSC) && !(neg is SSC);
  print pos is SSC, " ", zero is SSC, " ", big is SSC, " ", neg is SSC, "\n"; // true false false false
  assert pos is SE && zero is SE && big is SE && !(neg is SE);
  print pos is SE, " ", zero is SE, " ", big is SE, " ", neg is SE, "\n"; // true true true false
  assert pos is SQ && big is SQ && neg is SQ;
  assert !(zero is SQ) by { assert !Differ(zero.x, 0); }
  print pos is SQ, " ", zero is SQ, " ", big is SQ, " ", neg is SQ, "\n"; // true false true true
  var sc: SC := pos;
  assert sc is SSC;
  print sc is SSC, "\n"; // true
}

method Nullable() {
  var pos: C? := new C(4, 1);
  var neg: C? := new C(-3, 0);
  var nul: C? := null;
  assert pos is SC && !(neg is SC) && !(nul is SC);
  print pos is SC, " ", neg is SC, " ", nul is SC, "\n"; // true false false
  assert pos is NC && !(neg is NC) && nul is NC;
  print pos is NC, " ", neg is NC, " ", nul is NC, "\n"; // true false true
  assert pos is NN && !(neg is NN) && !(nul is NN);
  print pos is NN, " ", neg is NN, " ", nul is NN, "\n"; // true false false
  var t: T?, n: T? := pos, null;
  assert t is NC && n is NC && !(n is SC) && t is STQ && n is STQ && !(n is ST);
  print t is NC, " ", n is NC, " ", n is SC, " ", t is STQ, " ", n is STQ, " ", n is ST, "\n"; // true true false true true false
}

method FromTraits() {
  var c := new C(4, 1);
  var d := new C(-3, 0);
  var o := new Other();
  var t0: T, t1: T, t2: T, u: U := c, d, o, d;
  assert t0 is SC && !(t1 is SC) && !(t2 is SC) && !(u is SC);
  print t0 is SC, " ", t1 is SC, " ", t2 is SC, " ", u is SC, "\n"; // true false false false
  assert t0 is ST && !(t1 is ST) && t2 is ST;
  print t0 is ST, " ", t1 is ST, " ", t2 is ST, "\n"; // true false true
  assert t0 is STC && !(t1 is STC) && !(t2 is STC);
  print t0 is STC, " ", t1 is STC, " ", t2 is STC, "\n"; // true false false
  var o0: object, o1: object, o2: object, o3: object? := c, d, o, null;
  assert o0 is SC && !(o1 is SC) && !(o2 is SC) && !(o3 is SC);
  print o0 is SC, " ", o1 is SC, " ", o2 is SC, " ", o3 is SC, "\n"; // true false false false
  assert o0 is ST && !(o1 is ST) && o2 is ST && !(o3 is ST);
  print o0 is ST, " ", o1 is ST, " ", o2 is ST, " ", o3 is ST, "\n"; // true false true false
  assert o2 is SO && !(o3 is SO) && t2 is SO;
  print o2 is SO, " ", o3 is SO, " ", t2 is SO, "\n"; // true false true
  // The verifier ignores the constraint of SO here (issue 988), so "!(o0 is SO)" cannot be asserted
  print o0 is SO, " ", c is SO, " ", t1 is SO, "\n"; // false false false
  var a := new int[2];
  var b := new int[1];
  assert a is SA && !(b is SA);
  print a is SA, " ", b is SA, "\n"; // true false
}

method Next(c: C, count: array<int>) returns (r: C)
  requires count.Length == 1
  modifies count
  ensures r == c && count[0] == old(count[0]) + 1
{
  count[0] := count[0] + 1;
  r := c;
}

function Fun(c: C): C { c } by method { print "once "; return c; }
function FunT(t: T): T { t } by method { print "once "; return t; }

method Guards() {
  var c := new C(2, 1);
  var z := new C(0, 1);
  if c is SC { print 10 / (c as SC).x, "\n"; } else { assert false; } // 5
  if z is SC { assert false; print 10 / (z as SC).x, "\n"; } else { print "no\n"; } // no
  assert Fun(c) is SC && !(Fun(z) is SC);
  var b, b' := Fun(c) is SC, Fun(z) is SC;
  print b, " ", b', "\n"; // once once true false
  assert FunT(c) is SC && !(FunT(z) is SC);
  b, b' := FunT(c) is SC, FunT(z) is SC;
  print b, " ", b', "\n"; // once once true false
  var n: C, i := c, 3;
  while i > 0 && n is SC
    invariant (n == c && i == 3) || (n == z && i == 2)
  {
    n := z;
    i := i - 1;
  }
  assert n == z && i == 2;
  print i, "\n"; // 2
  var s := [c, z, c];
  var f := (j: int) requires 0 <= j < 3 => s[j] is SC;
  assert f(0) && !f(1) && f(2);
  print f(0), " ", f(1), " ", f(2), "\n"; // true false true
  var w := var y := z; if y is SC then 1 else if y is SE then 2 else 3;
  assert w == 2;
  print w, "\n"; // 2
}

class G<X(==)> {
  const v: X
  const w: X
  constructor(v: X, w: X) ensures this.v == v && this.w == w { this.v := v; this.w := w; }
}
type SG<X(==)> = g: G<X> | g.v == g.w witness *
type SGI = g: SG<int> | g.v > 3 witness *
method Collections() {
  var pos := new C(4, 1);
  var zero := new C(0, 1);
  var big := new C(1000, 0);
  var neg := new C(-3, 0);
  var o := new Other();
  assert 100 / pos.x == 25 && 100 / big.x == 0;
  var s: set<C> := {pos, zero, big, neg};
  var t := set d: SC | d in s;
  assert t == {pos, big};
  print |t|, " ";
  var t2 := set d: SSC | d in s;
  assert pos in t2 && zero !in t2 && big !in t2 && neg !in t2;
  assert t2 == {pos};
  print |t2|, "\n";
  var q: seq<T> := [pos, zero, big, neg, o];
  var all := forall d: SC | d in q :: d.x >= 4;
  assert all;
  var ex := exists d: SC | d in q :: d.x == 0;
  assert !ex;
  print all, " ", ex, "\n";
  var first: SSC := pos;
  assert q[0] == first && first in q;
  var pick: SSC :| pick in q;
  print pick.x, "\n";
  var tt := set d: ST | d in q;
  assert big !in tt && neg !in tt && pos in tt && zero in tt && o in tt;
  assert tt == {pos, zero, o};
  print |tt|, "\n";
  var g := new G(4, 4);
  var h := new G(4, 5);
  var i := new G(2, 2);
  assert g is SG<int> && !(h is SG<int>) && g is SGI && !(h is SGI) && !(i is SGI);
  print g is SG<int>, " ", h is SG<int>, " ", g is SGI, " ", h is SGI, " ", i is SGI, "\n"; // true false true false false
  Gen(g, h);
}
method Gen<Y(==)>(g: G<Y>, h: G<Y>) requires g.v == g.w && h.v != h.w {
  assert g is SG<Y> && !(h is SG<Y>);
  print g is SG<Y>, " ", h is SG<Y>, "\n"; // true false
}

method Main() {
  Classes();
  Nullable();
  FromTraits();
  Guards();
  Collections();
}
