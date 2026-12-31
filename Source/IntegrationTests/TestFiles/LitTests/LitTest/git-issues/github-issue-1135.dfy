// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/1135): inside "old", a forall statement that calls a lemma
// crashed the verifier, and so did an opaque block, a loop without a body, the declaration of a variable whose type has
// references and, in an iterator, any call of a lemma.

class C { var f: int }

lemma Nothing() {}

function Id(x: int): int { x }

lemma Heap(c: C, x: int)
  requires c.f == 0
  ensures c.f + Id(x) == x
{}

method Crash(c: C) {
  assert old((assert true by { forall x: int { Nothing(); } } true));
}

method CallsInOldState(c: C)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((forall x: int { Heap(c, x); } assert forall x :: c.f + Id(x) == x; true));
  assert c.f == 1;
  assert false; // error
}

method NothingContradictoryInside(c: C)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((forall x: int { Heap(c, x); } assert false; true)); // error
}

method NothingAboutCurrentState(c: C)
  requires c.f == 0
  modifies c
{
  c.f := *;
  ghost var b := old((forall x: int { Heap(c, x); } true));
  assert c.f == 0; // error
}

method PreconditionInOldState(c: C)
  requires c.f == 1
  modifies c
{
  c.f := 0;
  ghost var b := old((forall x: int { Heap(c, x); } true)); // error
}

method LoopWithoutBody(c: C)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((assert true by {
    var i := 0;
    while i < 10
      invariant i <= 10 && c.f == 0
    assert i == 10 && c.f == 0;
    assert false; // error
  } true));
  assert c.f == 1;
}

method OpaqueBlock(c: C)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((assert c.f == 0 by {
    var i := 0;
    opaque
      ensures i == 1 && c.f == 0
    {
      i := 1;
      Heap(c, 0);
    }
    assert i == 1;
    assert i == 0; // error
  } true));
  assert c.f == 1;
}

method LocalVariables(c: C, s: seq<C>)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((assert c.f == 0 by {
    var d := c;
    assert d.f == 0 && allocated(d);
    var t: seq<C> :| t == s;
    if e: C? :| e != null && e.f == 0 {
      assert allocated(e);
      Heap(e, 0);
    }
    assert false; // error
  } true));
  assert c.f == 1;
}

iterator Iter(c: C) yields (x: int)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  ghost var b := old((Heap(c, 0); assert c.f == 0; true));
  b := old((forall x: int { Heap(c, x); } assert forall x :: c.f + Id(x) == x; true));
  assert c.f == 1;
  b := old((Heap(c, 0); assert false; true)); // error
}
