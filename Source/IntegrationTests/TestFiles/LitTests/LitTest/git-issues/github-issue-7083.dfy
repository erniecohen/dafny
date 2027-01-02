// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// A function that overrides one with a precondition is equal to it only where that precondition holds

trait J extends object {
  function Never(): int
    requires false
  function F(x: int): int
    requires x > 0
  function Unconditional(x: int): int
}

class C extends J {
  var data: int

  constructor ()
    ensures data == 0
  {
    data := 0;
  }

  // The override has a weaker precondition, so it may read more where the one of the trait does not hold
  function Never(): int
    reads this
  {
    data
  }

  function F(x: int): int
    reads if x > 0 then {} else {this}
    decreases x
  {
    if x > 0 then x + 1 else data
  }

  function Unconditional(x: int): int {
    x + 1
  }
}

method Override()
  ensures false
{
  var c := new C();
  ghost var a := c.Never();
  c.data := 1;
  ghost var b := c.Never();
  assert a == 0 && b == 1;
  assert a == b; // error: c.Never reads c.data
}

method OverrideArgument()
  ensures false
{
  var c := new C();
  ghost var a := c.F(0);
  c.data := 1;
  ghost var b := c.F(0);
  assert a == b; // error: c.F(0) reads c.data
}

method Valid(c: C, x: int)
  requires x > 0
{
  var j: J := c;
  assert j.F(x) == x + 1;
  assert j.Unconditional(x) == x + 1;
  ghost var y := c.Unconditional(-x);
  assert y == j.Unconditional(-x);
}

method ValidFromTrait(j: J, x: int)
  requires j is C && x > 0
{
  ghost var r := j.F(x);
  assert r == x + 1 == (j as C).F(x);
}
