// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"
// Regression (https://github.com/erniecohen/dafny/issues/841): a label could be used where the statement that
// declares it need not have been reached.  "reveal L" then assumed an assertion that had been proved only under
// conditions that do not hold there, which proves false.  Such a label is now out of scope.  The hidden
// --legacy-label-scope restores the old, unsound rule: see github-issue-841-legacy.dfy.

method ForallBody(x: int)
  requires x <= 0
{
  forall i | 0 <= i < 1 && x > 0
    ensures true
  {
    assert L: x > 0;
  }
  reveal L;  // error: L is not in scope here
  assert false;
}

method Break(x: int)
  requires x <= 0
{
  label B: {
    if x <= 0 { break B; }
    assert L: x > 0;
  }
  reveal L;  // error: L is not in scope here
  assert false;
}

method Expression(x: int)
  requires x <= 0
{
  var y := if x > 0 then assert L: x > 0; 1 else 0;
  reveal L;  // error: L is not in scope here
  assert false;
}

function F(x: int): int
  requires x > 0
{
  assert Other: x > 0; 1
}

method OtherDeclaration(x: int)
  requires x <= 0
{
  reveal Other;  // error: Other is not in scope here
  assert false;
}

// The same names can be used again, since the labels above are out of scope.
method Again(x: int)
  requires x <= 0
{
  forall i | 0 <= i < 1 && x > 0
    ensures true
  {
    assert L: x > 0;
  }
  assert L: x <= 0;
  reveal L;
}
