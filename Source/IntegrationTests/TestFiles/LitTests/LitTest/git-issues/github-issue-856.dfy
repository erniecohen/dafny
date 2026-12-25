// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --allow-warnings "%S/Inputs/github-issue-856-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/856): each of these refinements crashed Dafny.

abstract module Parent {
  datatype Res = Ok(v: int) | Err {
    predicate IsFailure() { Err? }
    function PropagateFailure(): Res requires IsFailure() { this }
    function Extract(): int requires !IsFailure() { v }
  }
  function F(): Res { Ok(1) }

  method AssignOrReturn() returns (r: Res) {
    var x :- F();
    r := Ok(x);
  }

  method Assign() returns (r: Res) {
    var x := 1;
    r := Ok(x);
  }

  class C {
    constructor BothBodies() {}
    constructor NoParentBody()
    method BothBodies'() {}
    method NoParentBody'()
    constructor Same() {}
  }
}

module Child refines Parent {
  method AssignOrReturn() returns (r: Res) {
    var x := 2; // error (at the parent's x): duplicate name
  }

  method Assign() returns (r: Res) {
    var x := 2; // error (at the parent's x): duplicate name
  }

  class C ... {
    method BothBodies() {} // error: a method cannot refine a constructor
    method NoParentBody() {} // error: a method cannot refine a constructor
    constructor BothBodies'() {} // error: a constructor cannot refine a method
    constructor NoParentBody'() {} // error: a constructor cannot refine a method
    constructor Same() {}
  }
}
