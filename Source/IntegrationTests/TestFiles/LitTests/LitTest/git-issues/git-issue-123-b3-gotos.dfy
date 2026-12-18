// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The B3 backend lowers Dafny's break and continue statements, and breaks out of
// labeled blocks, which Dafny translates to Boogie gotos, as the pinned Boogie's blocks
// jump: a continue reaches the loop's back edge, a break leaves with what held where it
// jumped, and a path that jumps out of a loop is not in that loop. Both backends report
// the same results here.

method Break(n: nat) returns (r: int)
  ensures r <= n
{
  var i := 0;
  r := 0;
  while i < n
    invariant i <= n && r <= i
  {
    if i == 5 { break; }
    r := r + 1;
    i := i + 1;
  }
}

method BreakKnowsOnlyTheLoopState(n: nat) returns (i: nat)
  ensures i == n
{
  i := 0;
  while i < n
    invariant i <= n
  {
    if i == 5 { break; }
    i := i + 1;
  }
}

method Continue(n: nat) returns (r: int)
  ensures 0 <= r <= n
{
  var i := 0;
  r := 0;
  while i < n
    invariant 0 <= i <= n && 0 <= r <= i
  {
    i := i + 1;
    if i % 2 == 0 { continue; }
    r := r + 1;
  }
}

method ContinueStillMaintains(n: nat) returns (r: int)
{
  var i := 0;
  r := 0;
  while i < n
    invariant r <= i
  {
    if i == 3 { r := r + 2; i := i + 1; continue; }
    i := i + 1;
  }
}

method ContinueStillTerminates(n: nat)
{
  var i := 0;
  while i < n
  {
    if i == 3 { continue; }
    i := i + 1;
  }
}

method Labeled(x: int) returns (y: int)
  ensures y >= 0
{
  label L: {
    if x < 0 { y := 0; break L; }
    y := x;
  }
}

method LabeledSkipsTheRest(x: int) returns (y: int)
  ensures y == x
{
  y := x;
  label L: {
    if x < 0 { break L; }
    y := y + 1;
    y := y - 1;
  }
  assert y == x;
  if x < 0 { y := 0; }
}

method BreakOuter(n: nat) returns (found: bool)
{
  var i := 0;
  found := false;
  label outer: while i < n
    invariant i <= n
  {
    var j := 0;
    while j < n
      invariant j <= n
    {
      if i + j == 7 { found := true; break outer; }
      j := j + 1;
    }
    i := i + 1;
  }
  assert found || i == n;
}

method BreakOuterKnowsNothingMore(n: nat) returns (found: bool)
{
  var i := 0;
  found := false;
  label outer: while i < n
    invariant i <= n
  {
    var j := 0;
    while j < n
      invariant j <= n
    {
      if i + j == 7 { found := true; break outer; }
      j := j + 1;
    }
    i := i + 1;
  }
  assert i == n;
}

method ContinueOuter(n: nat) returns (s: int)
  ensures s >= 0
{
  var i := 0;
  s := 0;
  label outer: while i < n
    invariant i <= n && s >= 0
  {
    i := i + 1;
    var j := 0;
    while j < n
      invariant j <= n
    {
      if j == i { s := s + 1; continue outer; }
      j := j + 1;
    }
  }
}

method ContinueOuterHavocsTheOuterLoop(n: nat) returns (s: int)
{
  var i := 0;
  s := 0;
  label outer: while i < n
    invariant i <= n
  {
    assert s == 0;
    i := i + 1;
    var j := 0;
    while j < n
      invariant j <= n
    {
      if j == i { s := s + 1; continue outer; }
      j := j + 1;
    }
  }
}

method ForBreak(a: array<int>, key: int) returns (index: int)
  ensures 0 <= index ==> index < a.Length && a[index] == key
{
  index := -1;
  for k := 0 to a.Length
    invariant index == -1
  {
    if a[k] == key { index := k; break; }
  }
}

method Vacuity(n: nat)
{
  var i := 0;
  while i < n
  {
    if i == 2 { break; }
    i := i + 1;
  }
  assert false;
}
