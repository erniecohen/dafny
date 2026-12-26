// RUN: %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %run --no-verify --target cs --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A newtype that extends a trait is compiled as its base type. Its values are boxed when they become trait values.
// https://github.com/erniecohen/dafny/issues/958

trait Tr {
  function f(): int
}

newtype A extends Tr = int {
  function f(): int { this as int }
}

newtype Native extends Tr = x: int | 0 <= x < 100 {
  function f(): int { 100 + this as int }
}

newtype Witnessed extends Tr = x: int | 40 < x witness 42 {
  function f(): int { this as int }
}

trait Of<X> {
  function f(): int
}

newtype Generic<X> extends Of<X> = seq<X> {
  function f(): int { |this| }
}

type Small = a: A | a < 10

// The types D and C have only one representation. They are controls: their values must not be converted.
datatype D extends Tr = D(n: int) {
  function f(): int { n }
}

class C extends Tr {
  constructor() { }
  function f(): int { 7 }
}

module Reported {
  // The examples of the issue

  trait Tr {
    function f(): int
  }

  newtype A extends Tr = int {
    function f(): int { 2 }
  }

  method P<T extends Tr>(x: T) {
    print (x as Tr).f(), "\n";
  }

  trait Of<T> {
    function g(): int
  }

  newtype B<T> extends Of<T> = seq<T> {
    function g(): int { |this| }
    method M<U>(u: U) returns (r: U, n: int) { r, n := u, g(); }
  }

  method Test() {
    var a: A := 5;
    P(a);

    var arr := new Tr[2](_ => a);
    print arr[0].f(), " ", arr[1].f(), "\n";
    var matrix := new Tr[1, 2]((_, _) => a);
    print matrix[0, 1].f(), "\n";

    var b: B<int> := [1, 2, 3];
    var _, n := b.M(true);
    print b.g(), " ", n, "\n";
    var o: Of<int> := b;
    var back := o as B<int>;
    print o.g(), " ", o is B<int>, " ", back, "\n";
  }
}

// Type parameters of methods and functions

method Cast<T extends Tr>(x: T) {
  print (x as Tr).f(), " ";
}

method Pass<U extends Tr>(x: U) {
  Cast(x);
  Cast<Tr>(x);
}

method Auto<T(0) extends Tr>() {
  var x: T := *;
  Cast(x);
}

method Default<T(0)>() {
  var x: T := *;
  print x, " ";
}

method GenericNewtype<X>(b: Generic<X>) {
  CastOf<X, Generic<X>>(b);
}

method CastOf<X, T extends Of<X>>(x: T) {
  print (x as Of<X>).f(), " ";
}

method Convert<T extends Tr>(t: Tr, x: T) requires t is T {
  var y := t as T;
  Cast(y);
}

method Count<T extends Tr>(x: T, n: nat) {
  if n == 0 {
    Cast(x);
  } else {
    Count(x, n - 1);
  }
}

function Value<T extends Tr>(x: T): int {
  (x as Tr).f()
}

// Type parameters of types

datatype Box<+T extends Tr> = Box(v: T) {
  method M() { print (v as Tr).f(), " "; }
  static method S(x: T) { Cast(x); }
}

datatype Pair<+T extends Tr> = Pair(fst: T, snd: bool)

datatype AutoBox<T(0) extends Tr> = AutoBox(v: T)

class K<T extends Tr> {
  var v: T
  constructor(v: T) { this.v := v; }
  method M() { Cast(v); }
  static method S(x: T) { Cast(x); }
}

trait WithBody<T extends Tr> extends object {
  method M(x: T) { Cast(x); }
  method Generic<U extends Tr>(u: U, x: T)
}

class V extends WithBody<A> {
  constructor() { }
  method Generic<U extends Tr>(u: U, x: A) {
    Cast(u);
    Cast(x);
  }
}

// The type parameter of this method has no bound

method Unrelated<X>(x: X, b: Box<A>, d: Box<D>) {
  Cast(b.v);
  Cast(d.v);
}

// Conversions of the type arguments of other types

method Elements<T extends Tr>(s: seq<T>) {
  var t: seq<Tr> := s;
  for i := 0 to |t| {
    print t[i].f(), " ";
  }
}

method Lambda<T extends Tr>(x: T) {
  var g: int -> Tr := (_: int) => x;
  print g(0).f(), " ";
}

method Arguments() {
  var a: A := 5;
  var g: int -> Tr := (_: int) => a;
  print g(0).f(), " ";
  var s: seq<A> := [a, a + 1];
  var t: seq<Tr> := s;
  print t[1].f(), " ";
  var nested: seq<seq<Tr>> := [s];
  print nested[0][0].f(), " ";
  var m: map<int, A> := map[1 := a];
  var n: map<int, Tr> := m;
  print n[1].f(), " ";
  var b: Box<A> := Box(a);
  var c: Box<Tr> := b;
  c.M();
  var ps: seq<Pair<A>> := [Pair(a, true)];
  var pt: seq<Pair<Tr>> := ps;
  print pt[0].fst.f(), " ";
  var bs: seq<Box<A>> := [b];
  var bt: seq<Box<Tr>> := bs;
  bt[0].M();
}

datatype E extends Tr = E {
  function f(): int { 11 }
}

method Main() {
  Reported.Test();

  var a: A := 5;
  var n: Native := 6;
  var small: Small := 3;
  Cast(a); Cast(n); Cast(small); Cast(D(8));
  var c := new C();
  Cast(c);
  print "\n";
  Pass(a); Pass(n); Pass(D(9)); print "\n";
  Auto<A>(); Auto<Native>(); Auto<Small>(); Auto<E>(); print "\n";
  Auto<Witnessed>(); Default<Pair<Witnessed>>(); Default<Pair<E>>(); GenericNewtype([true, false]); print "\n";
  Convert<A>(a as Tr, a); Convert<D>(D(3), D(4)); print "\n";
  Count(a, 3); print "\n";
  var h := Value<A>;
  print Value(n), " ", h(a), "\n";

  Box(a).M(); Box<A>.S(a); Box(D(2)).M(); print "\n";
  var ab: AutoBox<Native> := *;
  Cast(ab.v); print "\n";
  var k := new K<A>(a);
  k.M(); K<Native>.S(n); print "\n";
  var v := new V();
  v.M(a); v.Generic(n, a);
  var w: WithBody<A> := v;
  w.Generic(D(1), a); print "\n";

  Elements<A>([a, a + 1]); Elements<D>([D(1)]); print "\n";
  Lambda(n); print "\n";
  Arguments(); print "\n";
}
