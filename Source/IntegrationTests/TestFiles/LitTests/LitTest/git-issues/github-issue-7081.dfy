// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// A "reads" clause that depends on the heap says what the function reads only where the precondition holds

class C {
  var b: bool
  var x: int
}

function F(c: C): int
  requires c.b
  reads if c.b then {c} else {}
{
  c.x
}

method Read(c: C) returns (v: int, w: int)
  requires !c.b
  modifies c
  ensures v == w // error
{
  c.b := true;
  c.x := 1;
  v := F(c);
  c.x := 2;
  w := F(c);
}

twostate function T(c: C): int
  requires c.b
  reads if c.b then {c} else {}
{
  c.x
}

method ReadTwoState(c: C) returns (ghost v: int, ghost w: int)
  requires !c.b
  modifies c
  ensures v == w // error
{
  c.b := true;
  c.x := 1;
  v := T(c);
  c.x := 2;
  w := T(c);
}

method ReadValue(c: C, f: C ~> int) returns (v: int, w: int)
  requires c.b && f == F
  modifies c
  ensures v == w // error
{
  c.b := false;
  c.b := true;
  c.x := 1;
  v := f(c);
  c.x := 2;
  w := f(c);
}

twostate function U(c: C, d: C): int
  requires old(c.b)
  reads c, if c.b then {d} else {}

method ValidTwoState(c: C, d: C, e: C)
  requires c.b && e != c && e != d
  modifies e
{
  ghost var v := U(c, d);
  e.x := e.x + 1;
  assert v == U(c, d);
}

function G(c: C, d: C): int
  requires c.b
  reads c, if c.b then {d} else {}

method Valid(c: C, d: C, e: C)
  requires c.b && e != c && e != d
  modifies e, d
{
  ghost var v := G(c, d);
  e.x := e.x + 1;
  assert v == G(c, d);
  d.x := d.x + 1;
}
