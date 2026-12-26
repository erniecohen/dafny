// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/968): a datatype with a ghost constructor compiles its members to
// static members, so it did not implement the members of the traits that it extends.

trait Tr<T(0)> {
  method Ov() returns (r: T)
  method Two(x: T) returns (r: T, s: int)
  method Nothing()
  method Gen<U(0)>(u: U) returns (t: T, v: U)
  method Loop(n: nat, x: T) returns (r: T)
  function F(x: T): T
  function Character(c: char): char
  function ByMethod(x: T): T
  const c: T
  const seven: int := 7
  method Inherited() returns (r: T) {
    r := Ov();
  }
}

datatype HT<T(0)> extends Tr<T> = HT(x: T) | ghost HTG(y: int) {
  method Ov() returns (r: T) { r := *; }
  method Two(x: T) returns (r: T, s: int) { r, s := x, 5; }
  method Nothing() { print "nothing "; }
  method Gen<U(0)>(u: U) returns (t: T, v: U) { t, v := *, *; }
  method Loop(n: nat, x: T) returns (r: T) {
    if n == 0 { return x; }
    r := Loop(n - 1, x);
  }
  function F(x: T): T { x }
  function Character(c: char): char { c }
  function ByMethod(x: T): T { x } by method { var d: T := *; return x; }
  method Own() returns (r: T) { r := this.Ov(); }
}

// This datatype fixes the type parameter of the trait.
datatype HI extends Tr<int> = HI(x: int, z: bool) | ghost HIG(y: int) {
  method Ov() returns (r: int) { r := 1; }
  method Two(x: int) returns (r: int, s: int) { r, s := x, 6; }
  method Nothing() { print "nothing "; }
  method Gen<U(0)>(u: U) returns (t: int, v: U) { t, v := 8, u; }
  method Loop(n: nat, x: int) returns (r: int) {
    if n == 0 { return x; }
    r := Loop(n - 1, x + 1);
  }
  function F(x: int): int { x + 1 }
  function Character(c: char): char { c }
  function ByMethod(x: int): int { x + 2 }
}

// The type parameter plays no role in the fault.
trait Plain {
  method M() returns (r: int)
  function F(x: int): int
}
datatype D extends Plain = D(x: int) | ghost DG(y: int) {
  method M() returns (r: int) { r := 5; }
  function F(x: int): int { x + 1 }
}
// Control: a datatype without a ghost constructor, and an erased wrapper
datatype E extends Plain = E(x: int) | E2 {
  method M() returns (r: int) { r := 6; }
  function F(x: int): int { x + 2 }
}
datatype Erased extends Plain = Erased(x: int) {
  method M() returns (r: int) { r := 7; }
  function F(x: int): int { x + 3 }
}

method Use<T(0)>(t: Tr<T>, x: T) {
  var r := t.Ov();
  var a, b := t.Two(x);
  t.Nothing();
  var u, v := t.Gen(true);
  var l := t.Loop(3, x);
  print r, " ", a, " ", b, " ", u, " ", v, " ", l, " ", t.F(x), " ", t.Character('c'), " ", t.ByMethod(x), "\n";
  r := t.Inherited();
  print r, " ", t.c, " ", t.seven, "\n";
}

method UsePlain(p: Plain) {
  var r := p.M();
  print r, " ", p.F(10), "\n";
}

method Main() {
  var h := HT(3);
  var r := h.Ov();
  var a, b := h.Two(4);
  h.Nothing();
  var u, v := h.Gen(true);
  var l := h.Loop(3, 9);
  print r, " ", a, " ", b, " ", u, " ", v, " ", l, " ", h.F(4), " ", h.Character('d'), " ", h.ByMethod(5), "\n";
  r := h.Inherited();
  print r, " ", h.c, " ", h.seven, "\n";
  r := h.Own();
  print r, "\n";
  var f, g := h.F, h.ByMethod;
  print f(6), " ", g(7), "\n";
  Use(h, 7);
  Use(HT(true), true);

  var i := HI(3, true);
  r := i.Ov();
  a, b := i.Two(4);
  l := i.Loop(3, 9);
  print r, " ", a, " ", b, " ", l, " ", i.F(4), " ", i.Character('d'), " ", i.ByMethod(5), "\n";
  Use(i, 9);

  UsePlain(D(3));
  UsePlain(E(3));
  UsePlain(Erased(3));
  r := D(3).M();
  print r, " ", D(3).F(4), "\n";
}
