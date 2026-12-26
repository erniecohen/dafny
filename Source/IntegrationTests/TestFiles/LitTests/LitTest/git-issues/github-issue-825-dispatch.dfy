// RUN: %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// NONUNIFORM: Compares the verifier with one compiler; the encoding under test is that of the verifier
// RUN: %run --no-verify --target cs --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A newtype value seen as a trait value knows its newtype, https://github.com/erniecohen/dafny/issues/825.
// Everything that is printed here is also asserted, so the verifier and the compiled program must agree. Compiled
// code cannot compare trait values with ==, so facts about their equality are only asserted. What the C# compiler does not
// support, like implicit conversions to the trait in some places, is only verified, here or in github-issue-825.dfy.

trait Tr {
  function f(): int
  function g(): int { f() + 1 }
  method M() returns (r: int) ensures r == f() + 10 { r := f() + 10; }
}

newtype Pos extends Tr = x: int | x > 0 witness 1 {
  function f(): int { 1 }
}

newtype Any extends Tr = int {
  function f(): int { 2 }
}

// A subset type of a newtype has the boxes of the newtype
type Large = x: Pos | x > 3 witness 4

method Dispatch() {
  var a: Any := 5;
  var p: Pos := 5;
  var t: Tr := a;
  var u: Tr := p;
  assert a.f() == 2 && p.f() == 1 && t.f() == 2 && u.f() == 1;
  assert a.g() == t.g() == 3 && p.g() == u.g() == 2;
  print "dispatch: ", a.f(), p.f(), t.f(), u.f(), " ", a.g(), t.g(), p.g(), u.g(), "\n";
  var m := t.M();
  var n := u.M();
  assert m == 12 && n == 11;
  print "methods: ", m, " ", n, "\n";
}

method Tests() {
  var a: Any := 5;
  var p: Pos := 5;
  var t: Tr := a;
  var u: Tr := p;
  var t': Tr := a;
  assert t == t' && t == a && u == p;
  assert t != u && t != p && u != a;
  assert t is Any && !(t is Pos) && u is Pos && !(u is Any);
  print "is: ", t is Any, " ", t is Pos, " ", u is Pos, " ", u is Any, "\n";
  assert t as Any == a && u as Pos == p;
  print "as: ", t as Any, " ", u as Pos, " ", (u as Pos) as int + 1, "\n";
}

method SubsetTypes() {
  var l: Large := 5;
  var u: Tr := l;
  var p: Pos := 5;
  var v: Tr := p;
  var small: Pos := 2;
  var w: Tr := small;
  assert u == v && u is Pos && u is Large && w is Pos && !(w is Large);
  assert u.f() == 1 && (u as Large) == l;
  print "subset: ", u is Large, " ", w is Large, " ", u.f(), " ", u as Large, "\n";
}

function Upcast<T extends Tr>(x: T): Tr { x }
function Call<T extends Tr>(x: T): int { (x as Tr).g() }
function Identity<T>(x: T): T { x }
method Fresh<T extends Tr>(x: T) returns (y: T, ghost i: int) ensures y == x && i == (x as Tr).f() { y := x; i := (x as Tr).f(); }

method Generic() {
  var a: Any := 5;
  var p: Pos := 5;
  assert Upcast(a) != Upcast(p) && Upcast(a) == a as Tr;
  assert Call(a) == 3 && Call(p) == 2 && Call<Tr>(a) == 3 && Call<Tr>(p) == 2;
  print "generic: ", Call<Tr>(a), Call<Tr>(p), "\n";
  var q, i := Fresh(p);
  var r, j := Fresh(a);
  assert q == p && i == 1 && r == a && j == 2 && Identity(q) == p;
  print "results: ", q, " ", r, " ", Identity(q), "\n";
}

datatype Cell<T> = Cell(value: T)

method Collections() {
  var a: Any := 5;
  var p: Pos := 5;
  var t: Tr := a;
  var u: Tr := p;
  var s: seq<Tr> := [t, u, t];
  assert s[0].f() == 2 && s[1].f() == 1 && s[1] == p && s[0] == s[2] && s[0] != s[1];
  print "seq: ", s[0].f(), s[1].f(), "\n";
  ghost var x: set<Tr> := {t, u};
  assert |x| == 2 && t in x && p as Tr in x;
  ghost var m: map<Tr, int> := map[t := 10, u := 20];
  assert m[t] == 10 && m[u] == 20 && m[a as Tr] == 10;
  var ps: seq<Pos> := [p, 7];
  assert ps[0] == p && ps[1] == 7 && (ps[0] as Tr).f() == 1 && ps[0].g() == 2;
  var pset: set<Pos> := {p, 7};
  assert p in pset && 7 in pset;
  var pm: map<Pos, Any> := map[p := a];
  assert pm[5] == 5 && (pm[p] as Tr).f() == 2;
  print "elements: ", ps[1], " ", (ps[0] as Tr).f(), " ", p in pset, " ", (pm[p] as Tr).f(), "\n";
  var c := Cell(p);
  var d: Cell<Tr> := Cell(p as Tr);
  assert c.value == 5 && c.value.f() == 1 && d.value.f() == 1 && d.value == p;
  print "datatypes: ", c.value, " ", c.value.f(), d.value.f(), "\n";
}

class Holder {
  var p: Pos
  var t: Tr
  const c: Any
  constructor() ensures p == 6 && t == 6 as Any as Tr && c == 8 { p := 6; t := 6 as Any; c := 8; }
}

method Heap() {
  var h := new Holder();
  assert h.p.f() == 1 && h.t.f() == 2 && h.c.f() == 2;
  h.t := h.p;
  assert h.t == h.p && h.t.f() == 1 && h.t is Pos;
  h.p := h.p + 1;
  assert h.p == 7 && h.t as Pos == 6;
  print "fields: ", h.p, " ", h.t as Pos, " ", h.t.f(), " ", h.c, "\n";
  var arr := new Pos[3](i => 9);
  arr[1] := 4;
  assert arr[0] == 9 && arr[1] == 4 && (arr[1] as Tr).f() == 1;
  forall i | 0 <= i < 3 { arr[i] := 3; }
  assert arr[2] == 3;
  var brr := new Tr[2](i => (9 as Any) as Tr);
  brr[1] := arr[2];
  assert brr[0].f() == 2 && brr[1].f() == 1 && brr[1] == arr[2];
  var mat := new Any[2, 2]((i, j) => 1);
  mat[1, 1] := 6;
  assert mat[1, 1] == 6 && mat[0, 0] == 1 && mat[1, 1].g() == 3;
  print "arrays: ", arr[0], arr[1], arr[2], " ", brr[0].f(), brr[1].f(), " ", mat[1, 1], mat[0, 0], mat[1, 1].g(), "\n";
}

method Functions() {
  var next: Pos -> Pos := (x: Pos) => x + 1;
  var up: Pos -> Tr := (x: Pos) => x as Tr;
  var f: Tr -> int := (x: Tr) => x.f();
  var a: Any := 5;
  var p: Pos := 5;
  assert next(5) == 6 && up(5).f() == 1 && up(5) == p as Tr;
  assert a.f() == 2 && p.f() == 1 && f(a as Tr) == 2 && f(p as Tr) == 1;
  print "functions: ", next(5), " ", up(5).f(), " ", f(a as Tr), f(p as Tr), "\n";
}

method Allocated() {
  var a: Any := 5;
  var t: Tr := a;
  var s := [t];
  assert allocated(a) && allocated(t) && allocated(s);
}

method Main() {
  Dispatch();
  Tests();
  SubsetTypes();
  Generic();
  Collections();
  Heap();
  Functions();
  Allocated();
}
