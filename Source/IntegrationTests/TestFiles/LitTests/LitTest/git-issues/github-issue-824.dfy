// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-824-inherited-type.dfy" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/github-issue-824-positive.dfy" >> "%t"
// RUN: %verify --allow-deprecation --legacy-refined-local-types "%s" >> "%t"
// RUN: %verify --allow-deprecation --legacy-refined-local-types "%S/Inputs/github-issue-824-inherited-type.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/824): a refining method that gives an inherited local
// variable a value could also change the variable's type, while the inherited code stayed proved for the
// old type.  Now the variable keeps its type: a declaration without a type gets the type written in the
// inherited declaration (Inputs/github-issue-824-inherited-type.dfy), and a different type is an error.
// The hidden --legacy-refined-local-types restores the old, unsound rule, under which both files verify.

abstract module A {
  datatype D = D(x: int)
  type T(0)
  class C { }
  method Wide() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
  method Narrow() returns (r: int)
    ensures r == -1
  {
    var x: int;
    x := -1;
    r := x;
  }
  method Unrelated() returns (r: bool)
    ensures r
  {
    var x: int := *;
    r := x + 1 > x;
  }
  method Inferred() returns (r: bool)
    ensures r
  {
    var x :| x == 3;
    r := x + 1 > x;
  }
  method Null(c: C) returns (r: bool)
    ensures r
  {
    var x: C :| true;
    var y: C? := x;
    r := y != null;
  }
  method Inner() {
    var x: seq<nat> := *;
  }
}

module B refines A {
  method Wide... {
    var x: int := -1; // error: nat
  }
  method Narrow... ensures false {
    var x: nat := 0; // error: int
  }
  method Unrelated... {
    var x: bv1 := 1; // error: int
  }
  method Inferred... {
    var x := 3 as bv2; // error: int
  }
  method Null... {
    var x: C? := null; // error: C
  }
  method Inner... {
    var x: seq<int> := [-1]; // error: seq<nat>
  }
}
