// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The B3 backend lowers while loops as the pinned Boogie cuts them: invariants checked
// on entry and when an iteration is done, the loop's targets havocked at the head, the
// guard's negation after the loop, Dafny's guard break, and the termination and frame
// checks Dafny puts in the body. Both backends report the same results here.

method LoopTrue(n: nat) returns (s: int)
  ensures s == n
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && s == i
  {
    s := s + 1;
    i := i + 1;
  }
}

method EntryFails(n: nat) returns (s: int)
{
  s := 1;
  var i := 0;
  while i < n
    invariant s == i
  {
    s := s + 1;
    i := i + 1;
  }
}

method MaintainFails(n: nat) returns (s: int)
{
  s := 0;
  var i := 0;
  while i < n
    invariant s == i
  {
    s := s + 2;
    i := i + 1;
  }
}

method ExitFails(n: nat) returns (s: int)
  ensures s == n + 1
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && s == i
  {
    s := s + 1;
    i := i + 1;
  }
}

method HavocNeeded(n: nat) returns (s: int)
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    s := s + 1;
    i := i + 1;
  }
  assert s == 0;
}

method Unchanged(n: nat) returns (s: int)
{
  s := 7;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    i := i + 1;
  }
  assert s == 7;
}

method Termination(n: int)
{
  var i := 0;
  while i != n
  {
    i := i + 1;
  }
}

method Nested(n: nat) returns (c: int)
  ensures c == n * n
{
  c := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && c == i * n
  {
    var j := 0;
    while j < n
      invariant 0 <= j <= n && c == i * n + j
    {
      c := c + 1;
      j := j + 1;
    }
    i := i + 1;
  }
}

method NestedWrong(n: nat) returns (c: int)
  ensures c == n * n
{
  c := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && c == i * n
  {
    var j := 0;
    while j < n
      invariant 0 <= j <= n
    {
      c := c + 1;
      j := j + 1;
    }
    i := i + 1;
  }
}

method ReturnInLoop(n: nat) returns (r: int)
  ensures r >= 0
{
  var i := 0;
  while true
    decreases n - i
    invariant 0 <= i <= n
  {
    if i == n { return i; }
    i := i + 1;
  }
}

method ReturnInLoopWrong(n: nat) returns (r: int)
  ensures r > 0
{
  var i := 0;
  while true
    decreases n - i
    invariant 0 <= i <= n
  {
    if i == n { return i; }
    i := i + 1;
  }
}

method Vacuity(n: nat)
{
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    i := i + 1;
  }
  assert false;
}

class C { var f: int }

method HeapLoop(c: C, n: nat)
  modifies c
  ensures c.f == n
{
  c.f := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && c.f == i
  {
    c.f := c.f + 1;
    i := i + 1;
  }
}

method HeapFrame(c: C, d: C, n: nat)
  requires c != d
  modifies c
{
  var old_d := d.f;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    c.f := c.f + 1;
    i := i + 1;
  }
  assert d.f == old_d;
}

method HeapFrameOutside(c: C, d: C, n: nat)
  modifies c
{
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    d.f := 1;
    i := i + 1;
  }
}

method ForLoop(n: nat) returns (s: int)
  ensures s == n
{
  s := 0;
  for i := 0 to n
    invariant s == i
  {
    s := s + 1;
  }
}

method Alternative(x: int) returns (y: int)
  ensures y == 0
{
  y := x;
  while
    decreases if y < 0 then -y else y
  {
    case y < 0 => y := y + 1;
    case y > 0 => y := y - 1;
  }
}

method BodyLess(n: nat)
{
  var i := 0;
  while i < n
    invariant i <= n
  assert i == n;
}
