// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Acceptance controls for B3 P5 and P6: nondeterministic and guarded branches never drop
// a failing path, a rarely reached assertion is checked, a postcondition is checked at
// every normal return (also one reached by leaving a labeled block), and the termination
// checks Dafny emits for loops and recursion are kept. Each bad method has a good
// counterpart. Both backends report the same results here.

method NondetGood(x: int) returns (y: int)
  ensures y >= x
{
  if * { y := x; } else { y := x + 1; }
}

method NondetThenFails(x: int) returns (y: int)
  ensures y >= x
{
  if * { y := x - 1; } else { y := x; }
}

method NondetElseFails(x: int) returns (y: int)
  ensures y >= x
{
  if * { y := x; } else { y := x - 1; }
}

method CasesGood(x: int) returns (y: int)
  ensures y >= 0
{
  if
  case x >= 0 => y := x;
  case x <= 0 => y := -x;
}

method CasesOneFails(x: int) returns (y: int)
  ensures y >= 0
{
  if
  case x >= 0 => y := x;
  case x <= 0 => y := x;
}

method RarelyReachedGood(n: nat)
{
  var i := 0;
  while i < 1000
    invariant 0 <= i <= 1000
  {
    if i == 999 { assert i + 1 == 1000; }
    i := i + 1;
  }
}

method RarelyReachedFails(n: nat)
{
  var i := 0;
  while i < 1000
    invariant 0 <= i <= 1000
  {
    if i == 999 { assert i != 999; }
    i := i + 1;
  }
}

method LabeledBreakGood(x: int) returns (y: int)
  ensures y >= 0
{
  y := 0;
  label L: {
    if x < 0 { break L; }
    y := x;
  }
}

method LabeledBreakFails(x: int) returns (y: int)
  ensures y >= 0
{
  y := -1;
  label L: {
    if x < 0 { break L; }
    y := x;
  }
}

method LoopDecreases(n: nat)
{
  var i := n;
  while i > 0
    decreases i
  {
    i := i - 1;
  }
}

method LoopDoesNotDecrease(n: nat)
{
  var i := n;
  while i > 0
    decreases i
  {
    i := i + 0;
  }
}

method RecursionGood(n: nat)
  decreases n
{
  if n > 0 { RecursionGood(n - 1); }
}

method RecursionFails(n: int)
{
  if n != 0 { RecursionFails(n - 1); }
}

function FunctionGood(n: nat): nat
{
  if n == 0 then 0 else FunctionGood(n - 1)
}

function FunctionFails(n: int): int
{
  if n == 0 then 0 else FunctionFails(n - 1)
}

method MutualGood(n: nat)
  decreases n, 1
{
  if n > 0 { MutualHelper(n); }
}

method MutualHelper(n: nat)
  requires n > 0
  decreases n, 0
{
  MutualGood(n - 1);
}

method MutualFails(n: nat)
{
  MutualFailsHelper(n);
}

method MutualFailsHelper(n: nat)
{
  MutualFails(n);
}
