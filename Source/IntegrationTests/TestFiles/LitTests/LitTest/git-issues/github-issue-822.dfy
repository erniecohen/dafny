// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %run --allow-deprecation "%S/Inputs/github-issue-822-positive.dfy" >> "%t"
// RUN: %verify --allow-deprecation --legacy-dropped-inherited-statements "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/822): when a statement skeleton added a "for" loop,
// an "if" or "while" with cases, or a label on its own, the merge dropped the inherited
// statement in that place, while the postconditions that the statement established stayed assumed.  Now
// only a label on its own replaces an inherited statement: the same label on its own.  The hidden
// --legacy-dropped-inherited-statements restores the old, unsound rule, under which this file verifies.

abstract module A {
  method M() returns (r: int)
    ensures r == 1
  {
    var x: int;
    x := 1;
    r := x;
  }
}

// In each method the added postcondition holds only if the merge drops "x := 1;".
module IfCase refines A {
  method M() returns (r: int)
    ensures r == 0 // error
  {
    var x := 0;
    if case true => { }
  }
}

module WhileCase refines A {
  method M() returns (r: int)
    ensures r == 0 // error
  {
    var x := 0;
    while decreases 0 { case false => { } }
  }
}

module For refines A {
  method M() returns (r: int)
    ensures r == 0 // error
  {
    var x := 0;
    for i := 0 to 1 { }
  }
}

module LabeledFor refines A {
  method M() returns (r: int)
    ensures r == 0 // error
  {
    var x := 0;
    label L: for i := 0 to 1 { }
  }
}

module BareLabel refines A {
  method M() returns (r: int)
    ensures r == 0 // error
  {
    var x := 0;
    label L: assert true;
  }
}
