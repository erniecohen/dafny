// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full

// Regression (https://github.com/erniecohen/dafny/issues/1027): the C#, Java, JavaScript and Python code did not compile or crashed if a
// newtype inherited a member of a trait through its base newtype. In all languages, this was also so for the function value of a trait
// member for a newtype that extends the trait itself. The resolver crashed if the trait was generic.

trait Tr {
  function F(): int { 7 }
  function G(x: int): int { x + F() }
  function B(): int { 1 } by method { return 1; }
  const c: int := 11
  method P(x: int) returns (r: int) { print "P", x, " "; r := x + V(); }
  method Q() { print "Q", V(), "\n"; }
  method R2(x: int) returns (r: int, s: bool) { r := x + V(); s := true; }
  function V(): int
  function W(): int { 5 }
  function Gen<T>(t: T): (int, T) { (V(), t) }
}
newtype N extends Tr = x: int | 0 <= x < 100 {
  function V(): int { this as int + 1 }
  function Own(): int { this as int + 20 }
}
newtype M = n: N | n < 50
newtype L = n: M | n < 40
newtype Wide extends Tr = int { function V(): int { this as int * 2 } }
newtype Pos = x: Wide | 0 <= x < 200
newtype Neg = x: Pos | x < 20
type Sub = n: N | n < 60
newtype OverSub = n: Sub | n < 50
type SubM = n: M | n < 30
newtype Real extends Tr = real { function V(): int { this.Floor } }
newtype Real2 = x: Real | x >= 0.0
method All(m: M, l: L, a: Pos, b: Neg, o: OverSub, s: SubM, r: Real2) {
  print m.F(), l.F(), a.F(), b.F(), o.F(), s.F(), r.F(), "\n";
  print m.G(1), " ", l.G(1), " ", a.G(1), " ", b.G(1), " ", o.G(1), " ", s.G(1), " ", r.G(1), "\n";
  print m.B(), l.B(), a.B(), b.B(), o.B(), s.B(), r.B(), "\n";
  print m.c, " ", l.c, " ", a.c, " ", b.c, " ", o.c, " ", s.c, " ", r.c, "\n";
  print m.V(), " ", l.V(), " ", a.V(), " ", b.V(), " ", o.V(), " ", s.V(), " ", r.V(), "\n";
  print m.W(), " ", l.W(), " ", a.W(), " ", b.W(), " ", o.W(), " ", s.W(), " ", r.W(), "\n";
  print m.Own(), " ", l.Own(), " ", o.Own(), " ", s.Own(), "\n";
  print m.Gen(true), l.Gen(1), a.Gen(2), b.Gen(3), o.Gen('c'), s.Gen(4), r.Gen(5), "\n";
}
method Methods(m: M, l: L, a: Pos, b: Neg, o: OverSub, s: SubM, r: Real2) {
  var x := m.P(1); print x, "\n"; x := l.P(1); print x, "\n"; x := a.P(1); print x, "\n"; x := b.P(1); print x, "\n";
  x := o.P(1); print x, "\n"; x := s.P(1); print x, "\n"; x := r.P(1); print x, "\n";
  m.Q(); l.Q(); a.Q(); b.Q(); o.Q(); s.Q(); r.Q();
  var y; x, y := m.R2(1); print x, y, "\n"; x, y := b.R2(1); print x, y, "\n";
}
method Values(m: M, l: L, a: Pos, b: Neg, o: OverSub, s: SubM, r: Real2) {
  var f := [m.F, l.F, a.F, b.F, o.F, s.F, r.F]; print f[0](), f[1](), f[2](), f[3](), f[4](), f[5](), f[6](), "\n";
  var g := [m.G, l.G, a.G, b.G, o.G, s.G, r.G]; print g[0](1), g[1](1), g[2](1), g[3](1), g[4](1), g[5](1), g[6](1), "\n";
  var v := [m.V, l.V, a.V, b.V, o.V, s.V, r.V]; print v[0](), v[1](), v[2](), v[3](), v[4](), v[5](), v[6](), "\n";
  var h: bool -> (int, bool) := m.Gen; print h(true), "\n";
  var k: int -> (int, int) := b.Gen; print k(9), "\n";
}
method Main() {
  All(3, 4, 150, 6, 7, 8, 9.5); Methods(3, 4, 150, 6, 7, 8, 9.5); Values(3, 4, 150, 6, 7, 8, 9.5);
  Generic.Test();
  Both.Test();
}

module Generic {
  trait Tr<X> {
    function F(x: X): X { x }
    function H(x: X): (X, int) { (F(x), V()) }
    const c: int := 11
    method P(x: X) returns (r: X) { print "P", V(), " "; r := x; }
    function V(): int
  }
  trait Up<Y> extends Tr<Y> { function U(y: Y): (Y, int) { H(y) } }
  newtype N extends Tr<bool> = x: int | 0 <= x < 100 { function V(): int { this as int + 1 } }
  newtype M = n: N | n < 50
  newtype N2 extends Up<int> = x: int | 0 <= x < 100 { function V(): int { this as int + 2 } }
  newtype M2 = n: N2 | n < 50
  newtype L2 = n: M2 | n < 40
  method Test() {
    var m: M := 3; var a: M2 := 4; var l: L2 := 5;
    print m.F(true), " ", m.H(false), " ", m.c, " ", m.V(), "\n";
    print a.F(8), " ", a.H(9), " ", a.c, " ", a.V(), " ", a.U(10), "\n";
    print l.F(8), " ", l.H(9), " ", l.c, " ", l.V(), " ", l.U(10), "\n";
    var r := m.P(true); print r, "\n"; var s := l.P(6); print s, "\n";
    var f := m.F; var h := l.H; var u := l.U; print f(true), h(3), u(4), "\n";
  }
}

module Both {
  // the derived newtype extends another trait, or the same one, as well
  trait Tr { function F(): int { V() } function V(): int const c: int := 3 method P() { print "P", V(), "\n"; } }
  trait Tr2 { function A(): int { 9 } const d: int := 4 }
  newtype N extends Tr = x: int | 0 <= x < 100 { function V(): int { this as int + 1 } }
  newtype M extends Tr2 = n: N | n < 50
  newtype K extends Tr, Tr2 = n: N | n < 50
  newtype J = k: K | k < 5
  newtype I = k: M | k < 5
  method T(t: Tr) { print t.F(), t.c, "\n"; t.P(); }
  method T2(t: Tr2) { print t.A(), t.d, "\n"; }
  method Test() {
    var m: M := 3; var k: K := 2; var j: J := 1; var i: I := 4;
    print m.F(), m.c, m.V(), m.A(), m.d, "\n"; m.P();
    print k.F(), k.c, k.V(), k.A(), k.d, "\n"; k.P();
    print j.F(), j.c, j.V(), j.A(), j.d, "\n"; j.P();
    print i.F(), i.c, i.V(), i.A(), i.d, "\n"; i.P();
    T(k as Tr); T2(k as Tr2); T2(m as Tr2);
  }
}
