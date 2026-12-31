// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unchecked-ghost-targets "%S/Inputs/github-issue-1154-valid.dfy" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unchecked-ghost-targets --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%S/Inputs/github-issue-1154-valid.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1154): in a proof outside of a method, an update of the heap by
// the call of a lemma or by an assign-such-that statement was not reported, and crashed the verifier.

class Cell { var x: int  ghost var g: int }

lemma One() returns (r: int) { r := 1; }
lemma Two() returns (r: int, s: int) { r, s := 1, 2; }
lemma Holds(b: bool) requires b { }

datatype Result = Success(value: int) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result { this }
  function Extract(): int requires Success? { value }
}
lemma Try() returns (r: Result, s: int) ensures r.Success? { r, s := Success(1), 2; }

// ----- the targets: each of these must be rejected

function GhostField(c: Cell): int { assert true by { c.g := One(); } 0 }
function CompiledField(c: Cell): int { assert true by { c.x := One(); } 0 }
ghost function InGhostFunction(c: Cell): int { assert true by { c.x := One(); } 0 }
function ArrayElement(a: array<int>): int requires a.Length > 0 { assert true by { a[0] := One(); } 0 }
function MatrixElement(a: array2<int>): int requires a.Length0 > 0 && a.Length1 > 0 { assert true by { a[0, 0] := One(); } 0 }
function SecondResult(c: Cell): int { assert true by { var y; y, c.g := Two(); } 0 }
function BothResults(c: Cell): int {
  assert true by {
    c.g,
    c.x := Two();
  }
  0
}
function OrReturn(c: Cell): int { assert true by { var y; y, c.g :- assert Try(); } 0 }
function SuchThat(c: Cell): int { assert true by { c.g :| assume {:axiom} c.g == 1; } 0 }
function SuchThatCompiled(c: Cell): int { assert true by { c.x :| assume {:axiom} true; } 0 } // reported once, as before
ghost function SuchThatArray(a: array<int>): int requires a.Length > 0 { assert true by { a[0] :| assume {:axiom} true; } 0 }

// ----- the statements around it

function InIf(c: Cell, b: bool): int { assert true by { if b { { c.g := One(); } } } 0 }
function InLoop(c: Cell): int { assert true by { for i := 0 to 3 { c.g := One(); } } 0 }
function InOpaqueBlock(c: Cell): int { assert true by { opaque { c.g := One(); } } 0 }
function InHint(c: Cell): int { calc { 1; { c.g := One(); } 1; } 0 }
function InForall(c: Cell): int { assert true by { forall i: int ensures i == i { c.g := One(); } } 0 }
function InProofOfCall(c: Cell): int { assert true by { Holds(true) by { c.g := One(); } } 0 }
function InLambda(c: Cell): int -> int { x => assert true by { c.g := One(); } x }

// ----- the contexts

function Requires(c: Cell): int requires assert true by { c.g := One(); } true { 0 }
function Ensures(c: Cell): int ensures assert true by { c.g := One(); } true { 0 }
function Reads(c: Cell): int reads assert true by { c.g := One(); } c { 0 }
function Decreases(c: Cell): int decreases assert true by { c.g := One(); } 3 { 0 }
function Default(c: Cell, y: int := assert true by { c.g := One(); } 3): int { y }
function ByMethod(c: Cell): int { assert true by { c.g := One(); } 0 } by method { return 0; }
twostate function TwoState(c: Cell): int { assert true by { c.g := One(); } 0 }
datatype DefaultField = DefaultField(c: Cell, y: int := assert true by { c.g := One(); } 3)
class Constants {
  const c: Cell?
  ghost var g: int
  const InConstant: int := assert true by { if c != null { c.g := One(); } } 3
  ghost const InGhostConstant: int := assert true by { if c != null { c.g := One(); } } 3
  function ImplicitThis(): int { assert true by { g := One(); } 0 }
}
type Constraint = x: int | assert true by { var c: Cell? := null; if c != null { c.g := One(); } } x == 0
type Witness = x: int | x == 0 witness assert true by { var c: Cell? := null; if c != null { c.g := One(); } } 0
newtype NewtypeConstraint = x: int | assert true by { var c: Cell? := null; if c != null { c.g := One(); } } x == 0
newtype NewtypeWitness = x: int | x == 0 ghost witness assert true by { var c: Cell? := null; if c != null { c.g := One(); } } 0
