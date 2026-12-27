// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %verify --allow-warnings --legacy-label-scope "%S/Inputs/github-issue-841-unsound.dfy" >> "%t"
// RUN: %verify --allow-warnings --legacy-label-scope --type-system-refresh=false --general-newtypes=false "%S/Inputs/github-issue-841-unsound-legacy-resolver.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/841): positive and vacuity controls of the scope of
// labels, and the false proofs that the hidden --legacy-label-scope still allows.  By default, the labels in those
// files are out of scope: see github-issue-841.dfy.  Labels of assertions in expressions escaped only with
// --type-system-refresh.

class Cell { var f: int }

method Scope(c: Cell, x: int, b: bool)
  requires Pre: x > 0
  modifies c
{
  assert Direct: x > 0 by { reveal Pre; }
  { assert InBlock: x > 0 by { reveal Pre; } }
  c.f := 0;
  label Exit: {
    label Before: assert BeforeBreak: x > 0 by { reveal Pre; }
    c.f := 1;
    if b { break Exit; }
    c.f := 2;
  }
  assert old@Before(c.f) == 0;
  if * {
    reveal Direct;
    assert x > 0;
  } else if * {
    reveal InBlock;
    assert x > 0;
  } else if * {
    reveal BeforeBreak;
    assert x > 0;
  } else if * {
    assert x > 0;  // error: no assertion is revealed
  } else {
    reveal Pre, Direct, InBlock, BeforeBreak;
    assert false;  // error: the revealed assertions are consistent
  }
}

// Labels in a "forall" body, a "by" block and an expression can be used where they are declared.
method Inside(x: int)
  requires x > 0
{
  forall i | 0 <= i < x
    ensures i < x + 1
  {
    assert L: i < x;
    reveal L;
  }
  assert x > 0 by {
    assert L: x > 0;
    reveal L;
  }
  var y := (assert L: x > 0; reveal L; assert x > 0; x);
  assert y > 0;
}
