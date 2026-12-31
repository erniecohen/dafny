// RUN: %audit --use-basename-for-filename "%s" > "%t"
// RUN: %audit --report-format markdown-ietf "%s" >> "%t"
// RUN: %exits-with 3 %baredafny build "%S/Inputs/github-issue-1136-witness.dfy" --target lib --modular-termination --use-basename-for-filename --cores 2 --solver-path "%review-z3" --output "%t.doo" >> "%t"
// RUN: %exits-with 3 %baredafny build "%S/Inputs/github-issue-1136-such-that.dfy" --target lib --modular-termination --use-basename-for-filename --cores 2 --solver-path "%review-z3" --output "%t.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Regression (https://github.com/erniecohen/dafny/issues/1136): "dafny audit" missed an assume statement in the
// constraint or the witness of a type, in the value of a constant, in a default value of a datatype constructor and in
// the specification of an iterator, and "x :| assume P(x)" everywhere, so a library with that got a termination record.

include "Inputs/github-issue-1136-witness.dfy"

newtype NewtypeWitness = x: int | 0 <= x witness (assume {:axiom} false; 0)

newtype NewtypeConstraint = x: int | (assume {:axiom} false; 0 <= x) witness *

type SubsetWitness = x: int | 0 <= x witness (assume false; 0)

type SubsetGhostWitness = x: int | 0 <= x ghost witness (assume {:axiom} false; 0)

type SubsetConstraint = x: int | (assume {:axiom} false; 0 <= x) witness *

const Constant := (assume {:axiom} false; 0)

datatype Datatype =
  | First(x: int := (assume {:axiom} false; 0))
  | Second(x: int, nameonly y: int := (assume {:axiom} false; 0))
{
  const Member := (assume {:axiom} false; 0)
}

function DefaultValueAndBody(x: int := (assume {:axiom} false; 0)): int {
  assume {:axiom} false;
  0
}

iterator Iterator(x: int := (assume {:axiom} false; 0))
  requires (assume {:axiom} false; true)
  reads (assume {:axiom} false; {})
  modifies (assume {:axiom} false; {})
  yield requires (assume {:axiom} false; true)
  yield ensures (assume {:axiom} false; true)
  ensures (assume {:axiom} false; true)
  decreases (assume {:axiom} false; 0)
{
}

method SuchThat() {
  ghost var x: int :| assume {:axiom} false;
  x :| assume false;
}

// No findings
newtype PlainNewtype = x: int | 0 <= x witness (assert 0 <= 0; 0)
type PlainSubset = x: int | 0 <= x witness (assert 0 <= 0; 0)
const PlainConstant := (assert 0 <= 0; 0)
datatype PlainDatatype = Plain(x: int := (assert 0 <= 0; 0))
method PlainSuchThat() {
  ghost var x: int :| x == 0;
}

// The IETF report lists a module with no finding but one in a type that has no members
module OnlySubsetType {
  type SubsetType = x: int | 0 <= x witness (assume {:axiom} false; 0)
}
