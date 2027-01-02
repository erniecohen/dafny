// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The same for a two-state function. Only the old resolver lets the body of a function reveal a labeled precondition.

class C {
  var x: int
}

twostate function Old(c: C): int
  requires P: c.x == 1
  reads c
  ensures old(c.x) == 1 // error: P is about the current state
{
  old(reveal P; c.x)
}

twostate function Valid(c: C): int
  requires P: c.x == 1
  reads c
  ensures c.x == 1
{
  old(reveal P; c.x)
}
