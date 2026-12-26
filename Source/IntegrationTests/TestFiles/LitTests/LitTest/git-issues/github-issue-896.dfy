// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh "%s" >> "%t"
// RUN: %exits-with 2 %verify "%S/Inputs/github-issue-896-diverge.dfy" >> "%t"
// RUN: %exits-with 2 %verify --type-system-refresh "%S/Inputs/github-issue-896-diverge.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-896-valid.dfy" >> "%t"
// RUN: %verify --legacy-unchecked-const-proofs --allow-warnings "%S/Inputs/github-issue-896-false.dfy" >> "%t"
// RUN: %exits-with 2 %verify --allow-warnings "%S/Inputs/github-issue-896-false.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/896): a proof in the value of a constant was not checked for
// statements that a proof must not contain. This proved false, or crashed the verifier.

class Cell { var x: int  ghost var g: int  constructor() { } }

method Compiled() returns (r: int) { r := 1; }
ghost method Modify(c: Cell) modifies c { c.g := 1; }

// ----- each of these constants must be rejected

const AggregateHeapUpdate: int := assert true by { forall c: Cell | c.g == 7 { c.g := 3; } } 3
const Print: int := assert true by { print 3; } 3
const Expect: int := assert true by { expect true; } 3
const New: int := assert true by { var o := new object; } 3
const CompiledCall: int := assert true by { var y := Compiled(); } 3
const InCalc: int := calc { 1; { print 3; } 1; } 3
const InLambda: int -> int := x => assert true by { print 3; } 3
const Nested: int := var y := (assert true by { print 3; } 3); y
ghost const GhostConstant: int := assert true by { print 3; } 3

class Heap {
  const c: Cell?
  const HeapUpdate: int := assert true by { if c != null { c.x := 3; } } 3
  const GhostHeapUpdate: int := assert true by { if c != null { c.g := 3; } } 3
  const ModifyingCall: int := assert true by { if c != null { Modify(c); } } 3
  const ModifyingLoop: int :=
    assert true by { if c != null { var i := 0; while i < 3 modifies c decreases 3 - i { i := i + 1; } } } 3
}
class Class {
  const Instance: int := assert true by { print 3; } 3
  static const Static: int := assert true by { print 3; } 3
}
trait Trait { const InTrait: int := assert true by { print 3; } 3 }
datatype Datatype = Datatype { const InDatatype: int := assert true by { print 3; } 3 }
newtype Newtype = int { const InNewtype: int := assert true by { print 3; } 3 }

// ----- other expressions outside of bodies, which were already checked

function DefaultValue(x: int := assert true by { print 3; } 3): int { x }
datatype DefaultField = DefaultField(x: int := assert true by { print 3; } 3)
type Constraint = x: int | assert true by { print 3; } x == 0
type Witness = x: int | x == 3 witness assert true by { print 3; } 3
newtype NewtypeConstraint = x: int | assert true by { print 3; } x == 0
newtype NewtypeWitness = x: int | x == 3 ghost witness assert true by { print 3; } 3
