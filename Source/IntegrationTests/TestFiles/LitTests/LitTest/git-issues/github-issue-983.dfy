// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/983): a datatype value that is converted to a type with other type
// arguments keeps the type descriptors that it was constructed with. In JavaScript, Go and Python, the members of the datatype
// used those, so a constant without an initializer did not have the value for the static type, which the verifier uses.

type pos = x: int | 0 < x witness 1

// A constant without an initializer: its value depends only on the type arguments of the receiver.
datatype C<+T(0)> = C(x: T, y: int) | CC(z: int) {
  const j: (array<int>, T)
  const k := j.0
  function F(): array<int> { j.0 }
  function G<U(0)>(u: U): (array<int>, U, T) { (j.0, u, j.1) }
  function L(): () -> array<int> { () => j.0 }
  method M() returns (a: array<int>, t: T) ensures a == j.0 { a := j.0; t := *; }
  function B(): (a: array<int>) ensures a == j.0 { j.0 } by method { a := j.0; }
}
datatype Single<+T(0)> = Single(z: int) { const j: (array<int>, T) }
datatype Ghostly<+T(0)> = G0(z: int) | ghost G1 { const j: (array<int>, T) }
datatype Outer<+T(0)> = Outer(c: C<T>, s: seq<C<T>>) { const j: (array<int>, T) function In(): array<int> { c.j.0 } }
datatype Contra<-T(0)> = Contra(z: int) { method M() returns (t: T) { t := *; } }
class Cell<T> { var c: T constructor (c: T) ensures this.c == c { this.c := c; } }

method Id(c: C<int>) returns (r: C<int>) ensures r == c { r := c; }
function Widen(c: C<nat>): C<int> { c }

method Check(name: string, c: C<int>, z: C<int>)
  requires c == z
{
  assert c.j == z.j && c.F() == z.F() && c.k == z.k && c.G(true) == z.G(true) && c.L()() == z.L()() && c.B() == z.B();
  var a, t := c.M();
  assert a == z.j.0;
  var b := c.B();
  print name, ": ", c.j == z.j, " ", c.F() == z.F(), " ", c.k == z.k, " ", c.G(true) == z.G(true), " ",
    c.L()() == z.L()(), " ", a == z.j.0, " ", b == z.B(), "\n";
}

method Conversions(x: C<nat>, z: C<int>)
  requires x == CC(3) && z == CC(3)
{
  var y: C<int> := x;
  Check("assignment", y, z);
  Check("argument", x, z);
  var r := Id(x);
  Check("result", r, z);
  Check("function", Widen(x), z);
  var s: seq<C<nat>> := [x];
  var s': seq<C<int>> := s;
  Check("sequence", s'[0], z);
  var m: map<int, C<nat>> := map[0 := x];
  var m': map<int, C<int>> := m;
  Check("map", m'[0], z);
  var st: set<C<nat>> := {x};
  var st': set<C<int>> := st;
  var e :| e in st';
  Check("set", e, z);
  var o: Outer<nat> := Outer(x, s);
  var o': Outer<int> := o;
  Check("datatype", o'.c, z);
  Check("nested", o'.s[0], z);
  var oz: Outer<int> := Outer(z, [z]);
  print "outer: ", o'.j == oz.j, " ", o'.In() == z.j.0, "\n";
  assert o'.j == oz.j;
  var f: () -> C<nat> := () => x;
  var f': () -> C<int> := f;
  Check("arrow", f'(), z);
  var cell := new Cell<C<int>>(x);
  Check("field", cell.c, z);
  var a := new C<int>[1] [x];
  Check("array", a[0], z);
}

method Others(x: Single<nat>, z: Single<int>, gx: Ghostly<nat>, gz: Ghostly<int>, p: Contra<int>)
  requires x == Single(3) && z == Single(3) && gx == G0(3) && gz == G0(3)
{
  var y: Single<int> := x;
  assert y.j == z.j;
  print "single: ", y.j == z.j, "\n";
  var gy: Ghostly<int> := gx;
  assert gy.j == gz.j;
  print "ghost: ", gy.j == gz.j, "\n";
  var q: Contra<pos> := p;
  var t: pos := q.M();
  assert t > 0;
  print "contravariant: ", t > 0, "\n";
}

// different type arguments still give different constants
method Different(x: C<nat>, z: C<int>)
  requires x == CC(3) && z == CC(3)
{
  print "different: ", x.j.0 == z.j.0, "\n";
}

method Main() {
  Conversions(CC(3), CC(3));
  Others(Single(3), Single(3), G0(3), G0(3), Contra(0));
  Different(CC(3), CC(3));
}
