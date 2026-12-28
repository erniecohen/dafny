// RUN: %exits-with 2 %verify --allow-deprecation "%s" > "%t"
// RUN: %exits-with 2 %verify --allow-deprecation --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/github-issue-1045-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify --allow-deprecation "%S/Inputs/github-issue-1045-checked.dfy" >> "%t"
// RUN: %verify --allow-deprecation --legacy-refined-variable-assignment "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1045): a refining module may declare an inherited local
// variable again to give it a value, and an inherited field again to make it ghost. Such a variable counted as new, so
// the refining module could also assign to it, while the inherited code that depends on it was not checked again. Now it
// remains a variable of the refined module, to which a refining module cannot assign.
// The hidden --legacy-refined-variable-assignment restores the old, unsound rule, under which this file verifies,
// although each method of Assigning and Again breaks its postcondition.

abstract module Base {
  datatype Result = Failure | Success(value: int) {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Result { Failure }
    function Extract(): int requires Success? { value }
  }
  lemma Two() returns (a: int) ensures a == 2 { a := 2; }
  lemma Twice() returns (a: int, b: int) ensures a == b == 2 { a, b := 2, 2; }

  method Assign() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method SuchThat() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Havoc() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method OrReturn() returns (r: Result) ensures r == Success(1) { var x: int :| x == 1; r := Success(x); }
  method OrExpect() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Several() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method SeveralDeclared() returns (r: int) ensures r == 1 { var x: int, z: int :| x == z == 1; r := z; }
  method NoValue() returns (r: int) ensures r == 1 { var x: int; x := 1; if x == 1 { } r := x; }
  method HavocValue() returns (r: int) ensures r == 1 { var x: int := *; if x != 1 { x := 1; } if x == 1 { } r := x; }
  method Nested() returns (r: int) ensures r == 1 { { var x: int :| x == 1; r := x; } }
  method Conditional(b: bool) returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Match(d: Result) returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Loops() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Blocks() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Skeletons(b: bool) returns (r: int) ensures r == 1 {
    var x: int :| x == 1;
    if b { } else { }
    var i := 0;
    while i < 3 invariant x == 1 { i := i + 1; }
    r := x;
  }
  ghost method Ghost() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  lemma Lemma() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method GhostLocal() { ghost var x: int :| x == 1; assert x == 1; }
  iterator Iterator() yields (y: int) yield ensures y == 1 { var x: int :| x == 1; y := x; yield; }
  method Later() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }

  class Cell {
    var f: int
    const g: int
    constructor () ensures f == 1 { var x: int :| x == 1; f := x; }
    constructor Constant() ensures g == 1 { g := 1; }
    method Field() modifies this ensures f == 1 { f := 1; }
  }
}

module Assigning refines Base {
  method Assign() returns (r: int) {
    var x := 1;
    x := 2; // error
    ...;
  }
  method SuchThat() returns (r: int) {
    var x := 1;
    x :| x == 2; // error
    ...;
  }
  method Havoc() returns (r: int) {
    var x := 1;
    x := *; // error
    ...;
  }
  method OrReturn() returns (r: Result) {
    var x := 1;
    x :- Success(2); // error
    ...;
  }
  method OrExpect() returns (r: int) {
    var x := 1;
    x :- expect Success(2); // error
    ...;
  }
  method Several() returns (r: int) {
    var x := 1;
    var y;
    y, x := 3, 2; // error
    ...;
  }
  method SeveralDeclared() returns (r: int) {
    var x, z := 1, 1;
    z := 2; // error
    ...;
  }
  method NoValue() returns (r: int) {
    var x := 0;
    ...;
    if ... {
      x := 2; // error
    }
    ...;
  }
  method HavocValue() returns (r: int) {
    var x := 0;
    ...;
    if ... {
      x := 2; // error
    }
    ...;
  }
  method Nested() returns (r: int) {
    {
      var x := 1;
      { x := 2; } // error
      ...;
    }
  }
  method Conditional(b: bool) returns (r: int) {
    var x := 1;
    if b { x := 2; } else if !b { x := 3; } // error (twice)
    if { case b => x := 2; case !b => } // error
    ...;
  }
  method Match(d: Result) returns (r: int) {
    var x := 1;
    match d { case Failure => x := 2; case Success(_) => } // error
    ...;
  }
  method Loops() returns (r: int) {
    var x := 1;
    var i := 0;
    while i < 2 { x, i := 2, i + 1; } // error
    while decreases 4 - i { case i < 4 => x, i := 2, i + 1; } // error
    for j := 0 to 2 { x := 2; } // error
    ...;
  }
  method Blocks() returns (r: int) {
    var x := 1;
    label L: { x := 2; } // error
    opaque ensures x == 2 { x := 2; } // error
    modify {} { x := 2; } // error
    ...;
  }
  method Skeletons(b: bool) returns (r: int) {
    var x := 1;
    ...;
    if ... { x := 2; } else { x := 2; } // error (twice)
    ...;
    while ... {
      x := 2; // error
      ...;
    }
    ...;
  }
  ghost method Ghost() returns (r: int) {
    var x := 1;
    x := Two(); // error
    ...;
  }
  lemma Lemma() returns (r: int) {
    var x := 1;
    var y;
    y, x := Twice(); // error
    ...;
  }
  method GhostLocal() {
    ghost var x := 1;
    x := 2; // error
    ...;
    assert false; // holds only since x == 1 was assumed above
  }
  iterator Iterator ... {
    var x := 1;
    x := 2; // error
    ...;
  }
  method Later() returns (r: int) {
    ...;
  }

  class Cell ... {
    ghost var f: int
    ghost const g: int
    constructor () {
      var x := 1;
      x := 2; // error
      ...;
    }
    constructor Constant() {
      ...;
      g := 2; // error
    }
    method Field() {
      ...;
      f := 2; // error
    }
  }
}

// A second refinement of the same body.
module Again refines Assigning {
  method Later() returns (r: int) {
    var x := 1;
    x := 2; // error
    ...;
  }
}
