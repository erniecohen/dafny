// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --consistent-obligation-checks

// The assertions were checked against a frame that was not declared.

class C { var x: int }

iterator A(c: C) yields (y: int)
  reads c
  requires assert c.x == c.x; true
  yield requires assert c.x == c.x; true
  yield ensures assert c.x - c.x == 0; true
  ensures assert c.x - c.x == 0; true
{
  yield 1;
}

iterator B(c: C) yields (y: int)
  reads c
  yield ensures assert c.x == 0; true // error
  ensures assert c.x == 1; true // error
{
  yield 1;
}
