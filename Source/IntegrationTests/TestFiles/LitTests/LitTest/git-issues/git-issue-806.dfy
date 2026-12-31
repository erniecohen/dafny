// RUN: %exits-with 4 %verify --cores 2 --resource-limit 20000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 20000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 20000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --b3-join-threshold 0 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/806: B3 checked an assertion once for each path to it, so n branches in a
// row gave it 2^n goals. The paths join again where there are too many. Both backends give the same report.

class Cell {
  var f: int
}

// A local variable and the heap change in both arms.
method Sequential(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool, c: Cell) returns (y: int)
  modifies c
  ensures 8 <= y && c.f <= old(c.f) + 16
{
  y := 0;
  if a0 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a1 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a2 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a3 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a4 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a5 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a6 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
  if a7 { y := y + 1; c.f := c.f + 1; } else { y := y + 2; c.f := c.f + 2; }
}

// Only the path that takes every else arm gets to 16.
method OnePathFails(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool)
{
  var y := 0;
  if a0 { y := y + 1; } else { y := y + 2; }
  if a1 { y := y + 1; } else { y := y + 2; }
  if a2 { y := y + 1; } else { y := y + 2; }
  if a3 { y := y + 1; } else { y := y + 2; }
  if a4 { y := y + 1; } else { y := y + 2; }
  if a5 { y := y + 1; } else { y := y + 2; }
  if a6 { y := y + 1; } else { y := y + 2; }
  if a7 { y := y + 1; } else { y := y + 2; }
  assert y < 16; // fails
}

// No path makes both assumptions of a pair, so the arms do not contradict each other.
method Vacuity(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool, x: int)
{
  if a0 { assume {:axiom} x > 0; } else { assume {:axiom} x <= 0; }
  if a1 { assume {:axiom} x > 1; } else { assume {:axiom} x <= 1; }
  if a2 { assume {:axiom} x > 2; } else { assume {:axiom} x <= 2; }
  if a3 { assume {:axiom} x > 3; } else { assume {:axiom} x <= 3; }
  if a4 { assume {:axiom} x > 4; } else { assume {:axiom} x <= 4; }
  if a5 { assume {:axiom} x > 5; } else { assume {:axiom} x <= 5; }
  if a6 { assume {:axiom} x > 6; } else { assume {:axiom} x <= 6; }
  if a7 { assume {:axiom} x > 7; } else { assume {:axiom} x <= 7; }
  assert false; // fails
}

// A failure after many early returns names the one that fails.
method Returns(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool) returns (z: int)
  ensures z >= 0
{
  z := 0;
  if a0 { z := z + 1; }
  if a1 { z := z + 1; }
  if a2 { z := z + 1; }
  if a3 { z := z + 1; }
  if a4 { z := z + 1; }
  if a5 { z := z + 1; }
  if a6 { z := z + 1; }
  if a7 { z := z + 1; }
  if z == 3 {
    return;
  }
  if z == 5 {
    z := z - 6;
    return; // fails
  }
  z := 1;
}

// Which way the loops were left is still known after them.
method Loops(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool, n: nat) returns (y: int)
  ensures y == 1 || y == 2
{
  y := 0;
  if a0 { y := y + 1; }
  if a1 { y := y + 1; }
  if a2 { y := y + 1; }
  if a3 { y := y + 1; }
  if a4 { y := y + 1; }
  if a5 { y := y + 1; }
  if a6 { y := y + 1; }
  if a7 { y := y + 1; }
  label Out: for i := 0 to n {
    for j := 0 to n {
      if i + j == 7 {
        y := 2;
        break Out;
      }
    }
    if i == 9 {
      y := 1;
      return;
    }
  }
  if y != 2 {
    y := 1;
  }
}
