// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1160-unsound.dfy" >> "%t"
// RUN: %exits-with 0 %verify --allow-warnings --legacy-unchecked-ghost-targets "%S/Inputs/github-issue-1160-unsound.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy --allow-warnings --legacy-unchecked-ghost-targets "%S/Inputs/github-issue-1160-unsound.dfy" >> "%t"
// RUN: %run --allow-warnings --legacy-unchecked-ghost-targets "%S/Inputs/github-issue-1160-unsound.dfy" >> "%t"
// RUN: %exits-with 0 %verify --allow-warnings "%S/Inputs/github-issue-1160-valid.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy --allow-warnings "%S/Inputs/github-issue-1160-valid.dfy" >> "%t"
// RUN: %run --allow-warnings "%S/Inputs/github-issue-1160-valid.dfy" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings "%S/Inputs/github-issue-1160-vacuity.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1160): a call in a ghost context is erased, but its results could
// go to compiled variables, fields and array elements. And in a proof, whose effects are dropped after its goal is
// checked, a call or an assign-such-that statement could update the heap, so the goal was assumed in a state in which
// nothing had shown it.

class Cell {
  var f: int
  ghost var g: int
  constructor() { }
  constructor Set(c: Cell) modifies c { c.f := 1; }
  ghost constructor AfterNew(x: int) { new; f := One(); }
}

lemma One() returns (r: int) { r := 1; }
lemma Two() returns (r: int, s: int) { r, s := 1, 2; }
ghost method GhostOne() returns (r: int) { r := 1; }
twostate lemma TwoStateOne() returns (r: int) { r := 1; }
lemma Holds(b: bool) requires b { }

datatype Result = Success(value: int) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result { this }
  function Extract(): int requires Success? { value }
}
lemma Try() returns (r: Result, s: int) ensures r.Success? { r, s := Success(1), 2; }

// ----- the targets, in a ghost branch

method Out(ghost b: bool) returns (x: int) { x := 0; if b { x := One(); } }
method Local(ghost b: bool) { var x := 0; if b { x := One(); } }
method Field(ghost b: bool, c: Cell) modifies c { if b { c.f := One(); } }
method Element(ghost b: bool, a: array<int>) requires a.Length > 0 modifies a { if b { a[0] := One(); } }
method MatrixElement(ghost b: bool, a: array2<int>) requires a.Length0 > 0 && a.Length1 > 0 modifies a { if b { a[0, 0] := One(); } }
method SecondResult(ghost b: bool) returns (x: int) { x := 0; if b { var y; y, x := Two(); } }
method BothResults(ghost b: bool) returns (x: int, y: int) { // reported twice
  x, y := 0, 0;
  if b {
    x,
    y := Two();
  }
}
method OrReturn(ghost b: bool) returns (x: int) { x := 0; if b { var y; y, x :- assert Try(); } }
method GhostCallee(ghost b: bool) returns (x: int) { x := 0; if b { x := GhostOne(); } }
method TwoStateCallee(ghost b: bool) returns (x: int) { x := 0; if b { x := TwoStateOne(); } }

// ----- other ghost statements

method Else(ghost b: bool) returns (x: int) { x := 0; if b { } else { x := One(); } }
method Alternative(ghost b: bool) returns (x: int) { x := 0; if { case b => x := One(); case true => } }
method Match(ghost r: Result) returns (x: int) { x := 0; match r { case Success(_) => x := One(); case Failure => } }
method Loop(ghost n: nat) returns (x: int) { x := 0; ghost var i := 0; while i < n { x := One(); i := i + 1; } }
method For(ghost n: nat) returns (x: int) { x := 0; for i := 0 to n { x := One(); } }
method Nested(ghost b: bool, d: bool) returns (x: int) { x := 0; if b { if d { { opaque { x := One(); } } } } }
method Labeled(ghost b: bool, c: Cell) modifies c { if b { label L: c.f := One(); } }
iterator Iterator(ghost b: bool) yields (x: int) { if b { x := One(); } }
function ByMethod(ghost b: bool): int { 0 } by method { var x := 0; if b { x := One(); } return 0; }
class InConstructor { var f: int  constructor(ghost b: bool) { new; if b { f := One(); } } }

// ----- ghost methods

ghost method GhostField(c: Cell) modifies c { c.f := One(); }
ghost method GhostElement(a: array<int>) requires a.Length > 0 modifies a { a[0] := One(); }
ghost method GhostSuchThat(c: Cell) modifies c { c.f :| assume {:axiom} true; }
ghost method GhostSuchThatElement(a: array<int>) requires a.Length > 0 modifies a { a[0] :| assume {:axiom} true; }
ghost method CompiledConstructor(c: Cell) returns (d: Cell) modifies c { d := new Cell.Set(c); }
lemma InLemma(c: Cell) { if false { c.f := One(); } }

// ----- proofs in methods

method ByField(c: Cell) modifies c { assert true by { c.f := One(); } }
method ByGhostField(c: Cell) modifies c { assert true by { c.g := One(); } }
method ByElement(a: array<int>) requires a.Length > 0 modifies a { assert true by { a[0] := One(); } }
method BySuchThat(c: Cell) modifies c { assert true by { c.g :| assume {:axiom} true; } }
method ByOfCall(c: Cell) modifies c { Holds(true) by { c.g := One(); } }
method Hint(c: Cell) modifies c { calc { 1; { c.g := One(); } 1; } }
method Forall(c: Cell) modifies c { forall i: int ensures true { c.g := One(); } }
ghost method InGhostMethod(c: Cell) modifies c { assert true by { c.g := One(); } }
ghost method InGhostMethodSuchThat(c: Cell) modifies c { assert true by { c.g :| assume {:axiom} true; } }
iterator InIterator(c: Cell) yields (x: int) modifies c { assert true by { c.g := One(); } }
method OuterVariable() { ghost var x := 0; assert true by { x := One(); } } // as before
