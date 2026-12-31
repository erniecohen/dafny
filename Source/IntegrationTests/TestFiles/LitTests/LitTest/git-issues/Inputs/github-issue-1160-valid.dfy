// See ../github-issue-1160.dfy. All of this is allowed: the targets are ghost, or belong to a ghost method or proof.

class Cell {
  var f: int
  ghost var g: int
  constructor() ensures g == 0 { f, g := 0, 0; }
  ghost constructor Ghost() ensures f == 1 { f := 1; new; g := One(); }
  constructor InitGhost(ghost b: bool) ensures b ==> g == 1 { g := 0; new; if b { g := One(); } }
  constructor BeforeNew(ghost b: bool) { ghost var x := 0; if b { x := One(); var y := One(); assert x == y; } g := x; }
}
class Bare { var f: int }

lemma One() returns (r: int) ensures r == 1 { r := 1; }
lemma Two() returns (r: int, s: int) ensures r == 1 && s == 2 { r, s := 1, 2; }
ghost method GhostOne() returns (r: int) ensures r == 1 { r := One(); }
twostate lemma TwoStateOne() returns (r: int) ensures r == 1 { ghost var x := One(); var y: int; y := One(); r := y; }
method Three() returns (r: int, ghost s: int) ensures r == s == 3 { r, s := 3, 3; }

datatype Result = Success(value: int) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result { this }
  function Extract(): int requires Success? { value }
}
lemma Try() returns (r: Result, s: int) ensures r == Success(1) && s == 2 { r, s := Success(1), 2; }

// ----- in ghost statements of compiled methods

method Declared(ghost b: bool) {
  if b {
    var x := One();
    var y, z := Two();
    var u, v;
    u, v := Two();
    var w: int;
    w := GhostOne();
    assert x == y == u == w == 1 && z == v == 2;
  }
}
method GhostOuter(ghost b: bool) returns (x: int, ghost y: int) ensures b ==> y == 1 {
  x, y := 7, 0;
  ghost var z := 0;
  if b { z := One(); y := z; y := One(); }
}
method GhostField(ghost b: bool, c: Cell) modifies c ensures b ==> c.g == 1 { if b { c.g := One(); } }
method Inferred() { var x := One(); var y, z := Two(); x := One(); assert x == y; }
method Statements(ghost n: nat, ghost r: Result) returns (ghost x: int) {
  x := 0;
  ghost var i := 0;
  while i < n { var y := One(); x := One(); i := i + y; }
  for j := 0 to n { var y; y := One(); x := y; }
  match r { case Success(v) => var y := One(); x := One(); assert y == 1; case Failure => x := One(); }
  if { case n > 0 => x := One(); case true => var y := One(); }
  var (p, q) := (1, 2);
  if r.Success? { var Success(v) := r; var y := v; y := One(); assert y == 1; }
  if n > 0 { var y :- assert One'(); assert y == 1; var u, v :- assert Try(); u, v :- assert Try(); assert u == 1; }
}
lemma One'() returns (r: Result) ensures r == Success(1) { r := Success(1); }
method Compiled() returns (x: int, y: int) { ghost var z; x, z := Three(); y, z := Three(); }
iterator Iterator(ghost b: bool) yields (x: int, ghost y: int) {
  if b { y := One(); var z := One(); }
  yield 1, 2;
}
function ByMethod(x: nat): int { x } by method { ghost var y := 0; if x == 3 { y := One(); } assert true by { var z := One(); } return x; }
method {:tailrecursion} Tail(n: nat, ghost b: bool) returns (x: int) { if b { var y := One(); } if n == 0 { return 3; } x := Tail(n - 1, b); }

// ----- in proofs

method Proofs(c: Cell) {
  assert true by { var x := One(); var y; y, x := Two(); assert x == 2; }
  calc { 1; { var x := One(); x := One(); assert x == 1; } 1; }
  forall i: int ensures i == i { var x := One(); x := One(); }
  if x: int :| x == 1 { var y := One(); y := One(); assert x == y; }
}
function InFunction(): int { assert true by { var x := One(); x := One(); assert x == 1; } 0 }
lemma InLemma() returns (x: int) ensures x == 1 { var y; y := One(); x := y; x := One(); }
lemma Return() returns (x: int) ensures x == 1 { x := One(); return; }

// ----- in ghost methods

ghost method Locals() returns (x: int, y: int) ensures x == 1 && y == 2 { x, y := Two(); var z; z, y := Two(); }
ghost method Field(c: Cell) modifies c ensures c.g == 1 { c.g := One(); c.g :| assume {:axiom} c.g == 1; }
ghost method NewGhost() returns (c: Cell, d: Bare) ensures c.f == 1 { c := new Cell.Ghost(); d := new Bare; }
ghost method NewLocal() { var c := new Cell.Ghost(); assert c.f == 1; }

// ----- in a refining module

abstract module Base {
  import opened Lemmas
  ghost method G() returns (x: int) ensures x == 1
  method M(ghost b: bool) returns (x: int, ghost y: int) ensures b ==> y == 1 { x, y := 0, 0; if b { y := One(); } }
}
module Lemmas { lemma One() returns (r: int) ensures r == 1 { r := 1; } }
module Refining refines Base {
  ghost method G() returns (x: int) { x := One(); }
  method M(ghost b: bool) returns (x: int, ghost y: int) { ...; if ... { ...; var z := One(); } }
}

method Main() {
  Declared(true);
  var x, y := GhostOuter(true);
  var c := new Cell.InitGhost(true);
  GhostField(true, c);
  assert y == c.g;
  Inferred();
  ghost var s := Statements(3, Success(4));
  var t := Tail(4, true);
  Proofs(c);
  var u, v := Refining.M(true);
  print x, t, ByMethod(3), u, "\n"; // 7330
}
