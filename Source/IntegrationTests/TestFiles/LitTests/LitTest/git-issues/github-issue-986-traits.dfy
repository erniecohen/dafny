// RUN: %testDafnyForEachCompiler "%s" -- --general-traits=full --type-system-refresh=true

// This is the counterpart of github-issue-986.dfy for datatypes and newtypes that extend traits.

trait T { function V(): int }
datatype D extends T = D(x: int) | E { function V(): int { if D? then x else 0 } }
datatype D2 extends T = D2(y: int) { function V(): int { y } }
type SD = d: D | d.D? && d.x > 0 witness D(1)
type SSD = d: SD | d.x < 10 witness D(1)
type ST = t: T | t.V() > 0 witness *
trait TX<X> { }
datatype P<X> extends TX<X> = P(a: X, n: int) | PE
type SP<X> = p: P<X> | p.P? && p.n > 0 witness *
type SPI = p: SP<int> | p.a > 0 witness P(1, 1)
newtype N extends T = x: int | x >= 0 { function V(): int { this as int } }
newtype N16 extends T = x: int | 0 <= x < 1000 { function V(): int { this as int } }
type SN = n: N | n > 3 witness 4
type SN16 = n: N16 | n > 3 witness 4
method Main() {
  var a: T, b: T, c: T, e: T, f: T := D(-3), D(5), D(20), E, D2(5);
  assert !(a is SD) && b is SD && c is SD && !(e is SD) && !(f is SD);
  print a is SD, " ", b is SD, " ", c is SD, " ", e is SD, " ", f is SD, "\n"; // false true true false false
  assert !(a is SSD) && b is SSD && !(c is SSD) && !(e is SSD) && !(f is SSD);
  print a is SSD, " ", b is SSD, " ", c is SSD, " ", e is SSD, " ", f is SSD, "\n"; // false true false false false
  assert (a as D).V() == -3 && (b as D).V() == 5 && (e as D).V() == 0 && (f as D2).V() == 5;
  assert !(a is ST) && b is ST && !(e is ST) && f is ST;
  print a is ST, " ", b is ST, " ", e is ST, " ", f is ST, "\n"; // false true false true
  var d := D(-3);
  assert !(d is SD) && !(d is SSD) && !(d is ST);
  print d is SD, " ", d is SSD, " ", d is ST, "\n"; // false false false
  var n: T, m: T, n16: T, m16: T := 2 as N, 7 as N, 2 as N16, 7 as N16;
  assert !(n is SN) && m is SN && !(n16 is SN) && !(m16 is SN) && n is N;
  print n is SN, " ", m is SN, " ", n16 is SN, " ", m16 is SN, " ", n is N, "\n"; // false true false false true
  assert !(n16 is SN16) && m16 is SN16 && !(m is SN16) && n16 is N16;
  print n16 is SN16, " ", m16 is SN16, " ", m is SN16, " ", n16 is N16, "\n"; // false true false true
  var p: TX<int>, q: TX<int>, r: TX<int>, z: TX<int> := P(1, 1), P(-1, 1), P(1, -1), PE;
  assert p is SP<int> && q is SP<int> && !(r is SP<int>) && !(z is SP<int>);
  print p is SP<int>, " ", q is SP<int>, " ", r is SP<int>, " ", z is SP<int>, "\n"; // true true false false
  assert p is SPI && !(q is SPI) && !(r is SPI) && !(z is SPI);
  print p is SPI, " ", q is SPI, " ", r is SPI, " ", z is SPI, "\n"; // true false false false
}
