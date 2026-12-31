// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --consistent-obligation-checks "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-refined-assign-or-return "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1031): a refining module could add a ":-" statement
// to an inherited body, and the inherited postconditions were not checked where that statement returns a failure,
// so a verified method could break its contract. They are now checked there, as they are at a "return" statement that the refining module
// adds. The hidden --legacy-refined-assign-or-return restores the old, unsound rule, under which only the errors
// marked "always" remain.

abstract module Base {
  datatype Result = Failure | Success(value: int) {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Result { Failure }
    function Extract(): int requires Success? { value }
  }
  datatype Outcome = Fail | Pass {
    predicate IsFailure() { Fail? }
    function PropagateFailure(): Outcome { Fail }
  }
  class Cell {
    var f: int
    constructor () { }
  }

  method Compute() returns (r: Result) { r := Failure; }

  method Variable() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method Assignment() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method NoLeftHandSide() returns (r: Outcome) ensures r == Pass { r := Pass; }
  method OfCall() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method Plain() returns (r: Result) ensures r == Success(1) { r := Success(1); }

  method InIf(b: bool) returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method InIfCase(b: bool) returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method InMatch(o: Outcome) returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method InWhile() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method InFor() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method InLabeledBlock() returns (r: Result) ensures r == Success(1) { r := Success(1); }

  method InInheritedIf(b: bool) returns (r: Result) ensures r == Success(1) {
    if b { r := Success(1); } else { r := Success(1); }
  }
  method InInheritedLoop() returns (r: Result) ensures r == Success(1) {
    var i := 0;
    while i < 3 { i := i + 1; }
    r := Success(1);
  }
  method InInheritedModify(c: Cell) returns (r: Result) modifies c ensures r == Success(1) {
    modify c;
    r := Success(1);
  }
  method State(c: Cell) returns (r: Result) modifies c ensures c.f == 1 {
    c.f := 0;
    c.f := 1;
    r := Success(1);
  }

  lemma InLemma() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  twostate lemma InTwoStateLemma(c: Cell) returns (r: Result) ensures r == Success(1) { r := Success(1); }
  ghost method InGhostMethod() returns (r: Result) ensures r == Success(1) { r := Success(1); }

  method OwnPostcondition() returns (r: Result) { r := Success(1); }

  method NeverFails() returns (r: Result) ensures r == Success(1) { r := Success(1); }
  method HoldsForFailure() returns (r: Result) ensures r.Success? ==> r.value == 1 { r := Success(1); }
  method Keywords() returns (r: Result) ensures r == Success(1) { r := Success(1); }
}

module Refining refines Base {
  method Variable() returns (r: Result) {
    var x :- Failure; // error
  }
  method Assignment() returns (r: Result) {
    var x: int;
    x :- Failure; // error
  }
  method NoLeftHandSide() returns (r: Outcome) {
    :- Fail; // error
  }
  // The call may allocate, so the whole body is checked again, also without this fix.
  method OfCall() returns (r: Result) {
    var x :- Compute(); // error (always)
  }
  // For comparison: the other statement that returns.
  method Plain() returns (r: Result) {
    return Failure; // error (always)
  }

  method InIf(b: bool) returns (r: Result) {
    if b {
      var x :- Failure; // error
    }
  }
  method InIfCase(b: bool) returns (r: Result) {
    if {
      case b => var x :- Failure; // error
      case true =>
    }
  }
  method InMatch(o: Outcome) returns (r: Result) {
    match o {
      case Fail => var x :- Failure; // error
      case Pass =>
    }
  }
  method InWhile() returns (r: Result) {
    var i := 0;
    while i < 3 {
      var x :- Failure; // error
      i := i + 1;
    }
  }
  method InFor() returns (r: Result) {
    for i := 0 to 3 {
      var x :- Failure; // error
    }
  }
  method InLabeledBlock() returns (r: Result) {
    label L: {
      var x :- Failure; // error
    }
  }

  method InInheritedIf... {
    if ... { } else {
      var x :- Failure; // error
    }
  }
  method InInheritedLoop... {
    ...;
    while ... {
      var x :- Failure; // error
      ...;
    }
  }
  method InInheritedModify... {
    modify ... {
      var x :- Failure; // error
    }
  }
  method State... {
    var x :- Failure; // error
    ...;
  }

  lemma InLemma() returns (r: Result) {
    var x :- Failure; // error
  }
  twostate lemma InTwoStateLemma(c: Cell) returns (r: Result) {
    var x :- Failure; // error
  }
  ghost method InGhostMethod() returns (r: Result) {
    var x :- Failure; // error
  }

  method OwnPostcondition() returns (r: Result)
    ensures r == Success(1)
  {
    var x :- Failure; // error (always)
  }

  // These are fine.
  method NeverFails() returns (r: Result) {
    var x :- Success(5);
    assert x == 5;
  }
  method HoldsForFailure() returns (r: Result) {
    var x :- Compute();
  }
  method Keywords() returns (r: Result) {
    var y :- assume {:axiom} Compute();
    var x :- expect Compute();
  }
}

// A statement that the first refinement adds is checked there. It is checked again where the body is refined again.
abstract module First refines Base {
  function Get(): Result
    ensures Get() == Success(2)

  method Variable() returns (r: Result) {
    var x :- Get();
  }
  method Assignment() returns (r: Result) {
    var x: int;
    x :- Failure; // error
  }
}

module Second refines First {
  function Get(): Result { Success(2) }

  method Variable... {
    ...;
    var y :- Failure; // error
  }
  method Assignment... {
    ...; // error (in the inherited statement)
  }
}
