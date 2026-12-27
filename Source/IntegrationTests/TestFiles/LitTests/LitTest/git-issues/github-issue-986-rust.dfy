// RUN: %testDafnyForEachCompiler "%s" -- --enforce-determinism --type-system-refresh=true --general-newtypes=true --general-traits=legacy
// RUN: %run --no-verify --target:rs --enforce-determinism --type-system-refresh=true --general-newtypes=true --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.rust.expect" "%t"

// The Rust compiler accepts this part of github-issue-986.dfy. Besides type tests from a class or trait, it covers subset types
// over numbers, where the Rust compiler used to evaluate only the constraint that is declared last.

trait T { function K(): int }
class C extends T {
  const x: int
  const k: int
  constructor(x: int, k: int) ensures this.x == x && this.k == k { this.x := x; this.k := k; }
  function K(): int { k }
}
class Other extends T { constructor() {} function K(): int { 5 } }
class G<X(==)> {
  const v: X
  const w: X
  constructor(v: X, w: X) ensures this.v == v && this.w == w { this.v := v; this.w := w; }
}
type SC = c: C | c.x > 0 witness *
type SSC = c: SC | 100 / c.x > 9 witness *
predicate Differ(a: int, b: int) { a != b }
type SQ = c: C | forall i | 0 <= i < 3 :: Differ(c.x, i) witness *
type NC = c: C? | c == null || c.x > 0
type ST = t: T | t.K() > 0 witness *
type SG<X(==)> = g: G<X> | g.v == g.w witness *
type SGI = g: SG<int> | g.v > 3 witness *

function Fun(c: C): C { c } by method { print "once "; return c; }

newtype N = x: int | x >= 0
type SN = n: N | n != 3
type SSN = n: SN | n != 4
type Pos = x: int | x > 0 witness 1
type Small = x: Pos | 100 / x > 9 witness 1
type Ones = s: seq<int> | forall i | 0 <= i < |s| :: s[i] == 1

method Main() {
  var pos := new C(4, 1);
  var zero := new C(0, 1);
  var big := new C(1000, 0);
  var o := new Other();
  assert 100 / pos.x == 25 && 100 / big.x == 0;
  assert pos is SC && !(zero is SC) && big is SC;
  print pos is SC, " ", zero is SC, " ", big is SC, "\n"; // true false true
  assert pos is SSC && !(zero is SSC) && !(big is SSC);
  print pos is SSC, " ", zero is SSC, " ", big is SSC, "\n"; // true false false
  assert pos is SQ;
  assert !(zero is SQ) by { assert !Differ(zero.x, 0); }
  print pos is SQ, " ", zero is SQ, "\n"; // true false
  var a: C?, b: C?, c: C? := pos, zero, null;
  assert a is SC && !(b is SC) && !(c is SC);
  print a is SC, " ", b is SC, " ", c is SC, "\n"; // true false false
  assert a is NC && !(b is NC) && c is NC;
  print a is NC, " ", b is NC, " ", c is NC, "\n"; // true false true
  var t0: T, t1: T, t2: T := pos, zero, o;
  assert t0 is SC && !(t1 is SC) && !(t2 is SC);
  print t0 is SC, " ", t1 is SC, " ", t2 is SC, "\n"; // true false false
  var t3: T := big;
  assert t0 is ST && t2 is ST && !(t3 is ST);
  print t0 is ST, " ", t2 is ST, " ", t3 is ST, "\n"; // true true false
  var n0: T?, n1: T?, n2: T? := pos, zero, null;
  assert n0 is SC && !(n1 is SC) && !(n2 is SC) && n0 is C && !(n2 is C) && n2 is C?;
  print n0 is SC, " ", n1 is SC, " ", n2 is SC, " ", n0 is C, " ", n2 is C, " ", n2 is C?, "\n"; // true false false true false true
  assert n0 is NC && !(n1 is NC) && n2 is NC;
  print n0 is NC, " ", n1 is NC, " ", n2 is NC, "\n"; // true false true
  assert Fun(pos) is SC && !(Fun(zero) is SC);
  var f0, f1 := Fun(pos) is SC, Fun(zero) is SC;
  print f0, " ", f1, "\n"; // once once true false
  var g := new G(4, 4);
  var h := new G(4, 5);
  var i := new G(2, 2);
  assert g is SG<int> && !(h is SG<int>) && g is SGI && !(h is SGI) && !(i is SGI);
  print g is SG<int>, " ", h is SG<int>, " ", g is SGI, " ", h is SGI, " ", i is SGI, "\n"; // true false true false false
  if t0 is SC { print (t0 as SC).x, "\n"; } // 4
  Objects();
  Numbers();
}

method Objects() {
  var c := new C(1, 0);
  var z := new C(0, 0);
  var o0: object, o1: object, o2: object? := c, z, null;
  assert (o0 as C).x == 1 && (o1 as C).x == 0;
  assert o0 is SC && !(o1 is SC) && !(o2 is SC);
  print o0 is SC, " ", o1 is SC, " ", o2 is SC, "\n"; // true false false
}

method Numbers() {
  var n := -5;
  assert !(n is N) && !(n is SN) && 5 is SN && !(3 is SN) && !(3 is SSN) && !(4 is SSN) && 5 is SSN;
  print n is N, " ", n is SN, " ", 5 is SN, " ", 3 is SN, "\n"; // false false true false
  print 3 is SSN, " ", 4 is SSN, " ", 5 is SSN, "\n"; // false false true
  assert !(0 is Small) && 5 is Small && !(50 is Small) && 100 / 5 == 20;
  print 0 is Small, " ", 5 is Small, " ", 50 is Small, "\n"; // false true false
  var s := {0, 5, 50};
  var t := set d: Small | d in s;
  assert t == {5};
  print |t|, "\n"; // 1
  assert !([1, 0][1] == 1);
  assert [1, 1] is Ones && !([1, 0] is Ones);
  print [1, 1] is Ones, " ", [1, 0] is Ones, "\n"; // true false
}
