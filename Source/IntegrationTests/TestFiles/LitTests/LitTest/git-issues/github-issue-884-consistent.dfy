// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --consistent-obligation-checks

// With this option, the "ensures" clauses are checked by assertions at the end of the body (issue 884).

class C { var f: int }

iterator FalseProof(c: C) yields (y: int)
  modifies c
  requires c.f == 0
  yield ensures c.f == 1
  ensures old(c.f) == 0 // error: it is 1 before the last call
{
  c.f := 1;
  yield 1;
}

iterator OneYield(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 2 && 0 / (old(c.f) + 2 - c.f + 1) == 0
{
  c.f := c.f + 1;
  yield 1;
  c.f := c.f + 2;
}
