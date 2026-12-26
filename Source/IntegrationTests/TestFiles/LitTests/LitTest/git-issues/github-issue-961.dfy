// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/961): the default of a total arrow type evaluated the default of
// its result type at each call, so two calls with the same arguments returned two different arrays.

datatype D = D(f: int -> array<int>, n: int)
datatype P<T(0)> = P(f: int -> T, n: int)

class C {
  var f: int -> array<int>
  var g: (int, bool) -> (array<int>, int)
  const k: int -> array<int>
  constructor () { }
}

class G<T(0)> {
  var f: int -> T
  constructor () { }
  method M() returns (h: int -> T) {
    h := *;
  }
}

method Local<T(0)>() returns (h: int -> T) {
  var g: int -> T := *;
  h := g;
}

newtype byte = x: int | 0 <= x < 256
newtype long = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
type Odd = x: int | x % 2 == 1 witness 7

method Main() {
  Arrays();
  Nested();
  Members();
  Values();
  Others();
}

method Arrays() {
  var f: int -> array<int> := *;
  assert f(3) == f(3);
  print f(3) == f(3), "\n";
  var z: () -> array<int> := *;
  assert z() == z();
  print z() == z(), "\n";
  var m: (int, bool, char) -> array2<int> := *;
  assert m(1, true, 'a') == m(1, true, 'a');
  print m(1, true, 'a') == m(1, true, 'a'), "\n";
}

method Nested() {
  var t: int -> (array<int>, int) := *;
  assert t(3).0 == t(3).0;
  print t(3).0 == t(3).0, "\n";
  var d: D := *;
  assert d.f(3) == d.f(3);
  print d.f(3) == d.f(3), "\n";
  var e: int -> D := *;
  assert e(1).f(3) == e(1).f(3);
  print e(1).f(3) == e(1).f(3), "\n";
  var p: P<array<int>> := *;
  assert p.f(3) == p.f(3);
  print p.f(3) == p.f(3), "\n";
  var n: int -> bool -> array<int> := *;
  assert n(3)(true) == n(3)(true);
  print n(3)(true) == n(3)(true), "\n";
  var a := new (int -> array<int>)[2];
  assert a[0](3) == a[0](3);
  print a[0](3) == a[0](3), "\n";
}

method Members() {
  var c := new C();
  assert c.f(3) == c.f(3);
  print c.f(3) == c.f(3), "\n";
  assert c.g(3, true).0 == c.g(3, true).0;
  print c.g(3, true).0 == c.g(3, true).0, "\n";
  assert c.k(3) == c.k(3);
  print c.k(3) == c.k(3), "\n";
  var g := new G<array<int>>();
  assert g.f(3) == g.f(3);
  print g.f(3) == g.f(3), "\n";
  var h := g.M();
  assert h(3) == h(3);
  print h(3) == h(3), "\n";
  var l := Local<array<int>>();
  assert l(3) == l(3);
  print l(3) == l(3), "\n";
}

// The result of the default function is still the default of the result type
method Values() {
  var a: int -> byte := *;
  var b: int -> long := *;
  var c: byte -> bv8 := *;
  var d: (byte, int) -> bv32 := *;
  var e: int -> bv100 := *;
  print a(1), " ", b(1), " ", c(1), " ", d(1, 2), " ", e(1), "\n";
  var f: bool -> bool := *;
  var g: int -> seq<int> := *;
  var h: int -> real := *;
  var i: int -> map<int, byte> := *;
  print f(true), " ", g(1), " ", h(1), " ", i(1), "\n";
  var j: int -> Odd := *;
  var k: int -> object? := *;
  var l: int -> (byte, int) := *;
  var m: int -> byte -> byte := *;
  print j(1), " ", k(1) == null, " ", l(1), " ", m(1)(2), "\n";
}

// Functions that are not defaults evaluate their bodies at each call
method Others() {
  var f: int -> int := x => x + 1;
  print f(1), " ", f(5), "\n";
  var g: int -> array<int> := *;
  var h := x => (g(x), x);
  assert h(3).0 == g(3);
  print h(3).0 == g(3), " ", h(3).1, " ", h(4).1, "\n";
}
