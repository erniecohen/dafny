// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --print "%t.dfy" "%s" >> "%t"
// RUN: %exits-with 4 %verify --rprint "%t.resolved.dfy" "%s" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy --print "%t.dfy" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1058: with --print, a local variable that a refining method declares
// without a type did not get the type of the inherited declaration.

module A {
  method NonNeg() returns (r: int) ensures r >= 0 {
    var x: nat :| true;
    r := x;
  }
}

module Negative refines A {
  method NonNeg() returns (r: int) { var x := -1; } // error: not a nat
}

module Positive refines A {
  method NonNeg() returns (r: int) { var x := 1; }
}

module Vacuity refines A {
  method NonNeg() returns (r: int) {
    var x := 1;
    ...;
    assert false; // error
  }
}
