// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --legacy-opaque-block-assignment "%s" >> "%t"
// RUN: %verify --allow-warnings "%S/Inputs/github-issue-1083-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// After an opaque block, a variable that the block may assign was still taken to be unassigned if it was unassigned
// before.  With --legacy-opaque-block-assignment, only the last method and the first constructor have an error.

type Big = x: int | 5 < x witness *

method GhostVariable() {
  ghost var x: int;
  if !assigned(x) {
    opaque ensures x == 5 { x := 5; }
    assert false; // error
  }
}

method CompiledVariable(t: int) returns (ghost before: bool)
  ensures before // error
{
  var x: int;
  before := assigned(x);
  opaque ensures x == t { x := t; }
}

method OutParameter() returns (x: Big) {
  ghost var before := assigned(x);
  opaque ensures x == 7 { x := 7; }
  assert before; // error
}

method AssignedOnOnePath(c: bool) {
  ghost var x: int;
  if !assigned(x) {
    opaque {
      if c { x := 5; }
    }
    assert !assigned(x); // error
  }
}

method Both() returns (x: int, y: int)
  ensures x == y
{
  ghost var before := assigned(x) || assigned(y);
  opaque ensures x == y { x, y := Pair(); }
  assert before; // error
}

method Pair() returns (x: int, y: int)
  ensures x == y
{
  x, y := 3, 3;
}

method Nested() {
  ghost var x: int;
  if !assigned(x) {
    opaque ensures x > 0 {
      opaque ensures x == 5 { x :| x == 5; }
    }
    assert false; // error
  }
}

method InsideOfNested() {
  opaque {
    ghost var x: int;
    if !assigned(x) {
      opaque ensures x == 5 { x := 5; }
      assert false; // error
    }
  }
}

method InLoop(n: nat) {
  ghost var x: int;
  ghost var before := assigned(x);
  for i := 0 to n
    invariant i > 0 ==> assigned(x)
  {
    opaque ensures x == i { x := i; }
  }
  assert n > 0 ==> before; // error
}

class Field {
  const f: Big
  ghost const g: Big

  constructor NotAssigned() {
    g := 7;
    opaque { f := 7; }
    new; // error
  }

  constructor Assigned() {
    g := 7;
    ghost var before := assigned(f);
    opaque ensures assigned(f) { f := 7; }
    new;
    assert before; // error
  }

  constructor AssignedInLoop() {
    g := 7;
    ghost var before := assigned(f);
    for i := 0 to 1
      invariant i > 0 ==> assigned(f)
    {
      opaque ensures assigned(f) { f := 7; }
    }
    new;
    assert before; // error
  }

  constructor AssignedByForall() {
    f := 7;
    ghost var before := assigned(g);
    opaque ensures assigned(g) {
      forall i: int { g := 7; }
    }
    new;
    assert before; // error
  }
}

method NotAssigned(c: bool) returns (r: int) {
  var x: int;
  opaque {
    if c { x := 5; }
  }
  r := x; // error
}
