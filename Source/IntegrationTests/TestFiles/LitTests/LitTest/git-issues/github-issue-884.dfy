// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// A caller of MoveNext takes "old" in the "ensures" clauses of an iterator to be the state before that call. The check
// at the end of the body took it to be the state at the start of the iterator, which proves "false".

class C {
  var f: int
  constructor() ensures f == 0 { f := 0; }
}

twostate predicate Same(c: C) reads c { old(c.f) == c.f }

iterator FalseProof(c: C) yields (y: int)
  modifies c
  requires c.f == 0
  yield ensures c.f == 1
  ensures old(c.f) == 0 // error: it is 1 before the last call
{
  c.f := 1;
  yield 1;
}

method FalseProofCaller() {
  var c := new C();
  var i := new FalseProof(c);
  var more := i.MoveNext();
  if more {
    more := i.MoveNext();
    if !more {
      assert false;
    }
  }
}

// Without a yield, the state before the first MoveNext counts

iterator NoYield(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 1
{
  c.f := c.f + 1;
}

iterator NoYieldStart(c: C) yields (y: int) modifies c reads c requires c.f == 0
  ensures old(c.f) == 0
{
}

iterator NoYieldCallerChange(c: C) yields (y: int) modifies c requires c.f == 0
  ensures old(c.f) == 0 // error: "reads" does not mention c, so the caller may change c.f before the first call
{
}

method NoYieldCaller() {
  var c := new C();
  var i := new NoYield(c);
  var more := i.MoveNext();
  if !more {
    assert c.f == 1;
    assert false; // error
  }
}

// One yield

iterator OneYield(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 2
{
  c.f := c.f + 1;
  yield 1;
  c.f := c.f + 2;
}

iterator OneYieldFromStart(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 3 // error
{
  c.f := c.f + 1;
  yield 1;
  c.f := c.f + 2;
}

method OneYieldCaller(c: C) modifies c {
  var i := new OneYield(c);
  var more := i.MoveNext();
  if more {
    more := i.MoveNext();
    if more {
      return;
    }
  }
  assert false; // error
}

// Exits from a loop that yields

iterator Exits(c: C, n: nat) yields (y: int) modifies c reads c
  ensures old(c.f) <= c.f <= old(c.f) + 5
{
  label Exit: {
    while true {
      c.f := c.f + 7;
      yield 0;
      if c.f == 100 { break Exit; }
      if c.f == 101 { c.f := c.f + 5; break Exit; }
      if c.f == 102 { break; }
      if c.f == 103 { c.f := c.f + 1; break; }
    }
    c.f := c.f + 0;
  }
}

iterator ExitBeforeYield(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) // error
{
  while true {
    c.f := c.f + 7;
    if c.f == 100 { break; }
    yield 0;
    if c.f == 101 { break; }
  }
}

iterator LabeledExit(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) // error
{
  label Exit: {
    while true {
      yield 0;
      if c.f == 100 { c.f := 3; break Exit; }
      if c.f == 101 { break; }
    }
  }
}

// The start of a loop iteration does not retain how the state before the last MoveNext relates to the current state,
// as for "yield ensures"

iterator LoopGuardExit(c: C, n: nat) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) // error
{
  var i := 0;
  while i < n {
    yield i;
    i := i + 1;
  }
}

// ...except that objects stay allocated

iterator LoopAllocation(c: C) yields (y: int) modifies c reads c
  ensures forall d: C {:trigger d.f} :: old(allocated(d)) ==> allocated(d)
{
  while * {
    yield 1;
  }
}

// Opaque blocks

iterator YieldInOpaqueBlock(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 1 // error
{
  c.f := 7;
  opaque
    ensures c.f == 7
    modifies this, c
  {
    yield 1;
    c.f := 7;
  }
  c.f := c.f + 1;
}

iterator OpaqueBlockAfterYield(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 1
{
  c.f := 7;
  yield 1;
  label A:
  opaque
    ensures c.f == old@A(c.f) + 1
    modifies c
  {
    c.f := c.f + 1;
  }
}

// Other expressions that use the old state

iterator TwoState(c: C) yields (y: C?) modifies c reads c
  ensures y != null && fresh(y) && unchanged(c) && Same(c)
{
  c.f := 8;
  yield null;
  y := new C();
}

iterator Fresh(c: C) yields (y: C?) modifies c reads c
  ensures y != null && fresh(y) // error
{
  var d := new C();
  yield d;
  y := d;
}

iterator Unchanged(c: C) yields (y: int) modifies c reads c
  ensures unchanged(c) // error
{
  yield 0;
  c.f := c.f + 1;
}

iterator Call(c: C) yields (y: int) modifies c reads c
  ensures Same(c) // error
{
  yield 0;
  c.f := c.f + 1;
}

// The check of the clause itself

iterator ClauseFromStart(c: C) yields (y: int) modifies c reads c requires c.f != 0
  ensures 1 / old(c.f) == 1 / old(c.f) // error: division by zero
{
  yield 1;
}

iterator ClauseFromYield(c: C) yields (y: int) modifies c reads c yield requires c.f != 0
  ensures 1 / old(c.f) == 1 / old(c.f)
{
  yield 1;
}

// An iterator that uses another one

iterator Outer(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 1
{
  yield 0;
  var i := new OneMore(c);
  var more := i.MoveNext();
  if more {
    yield 1;
    c.f := c.f + 1;
  }
}

iterator OuterWrong(c: C) yields (y: int) modifies c reads c
  ensures c.f == old(c.f) + 2 // error
{
  yield 0;
  var i := new OneMore(c);
  var more := i.MoveNext();
  if more {
    yield 1;
    c.f := c.f + 1;
  }
}

iterator OneMore(c: C) yields (y: int) modifies c
  ensures c.f == old(c.f) + 1
{
  yield 1;
  c.f := c.f + 1;
}

method OneMoreCaller(c: C) modifies c {
  c.f := 3;
  var i := new OneMore(c);
  var more := i.MoveNext();
  if more {
    c.f := 10;
    more := i.MoveNext();
    if !more {
      assert c.f == 11;
      assert false; // error
    }
  }
}

// Refinement

module Base {
  import opened Library

  iterator WithoutBody(d: D) yields (y: int) modifies d reads d
    ensures d.f == old(d.f)
  iterator WithBody(d: D) yields (y: int) modifies d reads d
  {
    d.f := d.f + 1;
    yield 1;
  }
}

module Library {
  class D { var f: int }
}

module Right refines Base {
  iterator WithoutBody ... { d.f := 8; yield 1; }
  iterator WithBody ... ensures d.f == old(d.f) { ...; }
}

module Wrong refines Base {
  iterator WithoutBody ... { yield 1; d.f := d.f + 1; } // error
  iterator WithBody ... ensures d.f == old(d.f) + 1 { ...; } // error
}
