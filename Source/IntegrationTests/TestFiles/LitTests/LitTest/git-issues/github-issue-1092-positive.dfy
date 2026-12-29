// RUN: %testDafnyForEachResolver "%s"

// "ensures" clauses of iterators that do not say that the iterator is still Valid() (issue 1092)

class C {
  var x: int
  constructor() ensures x == 0 { x := 0; }
  function F(): int reads this { x }
  opaque function G(): int reads this { x }
}

iterator Yields(n: nat) yields (y: int)
  ensures |ys| == n
{
  for i := 0 to n
    invariant |ys| == i
  {
    yield i;
  }
}

iterator AfterYield() yields (y: int)
  ensures _new == old(_new) && _reads == old(_reads) && _modifies == old(_modifies)
  ensures ys == old(ys) && fresh(_new - old(_new)) && unchanged(this`ys)
{
  yield 2;
}

iterator Parameter(n: nat) requires n == 3 ensures n == 3 && this.n == old(this.n) { }

iterator Inc(c: C) modifies c
  ensures c.x == old(c.x) + 1
  ensures c.F() == old(c.F()) + 1
{
  c.x := c.x + 1;
}

iterator OtherUnchanged(c: C) reads c ensures unchanged(c) && c.G() == old(c.G()) { }

iterator NewObjects() yields (d: C?) ensures _new == old(_new) {
  var c := new C();
  yield c;
}

iterator Array(a: array<int>) modifies a
  requires a.Length > 0
  yield requires a.Length > 0
  ensures a[0] == 5 && forall i | 1 <= i < a.Length :: a[i] == old(a[i])
{
  a[0] := 5;
}

// The verifier can't tell that n.Repr doesn't contain the iterator.
class Node {
  var next: Node?
  ghost var Repr: set<object>
  constructor() ensures Valid() && fresh(Repr) {
    next := null;
    Repr := {this};
  }
  ghost predicate Valid() reads this, Repr {
    this in Repr &&
    (next != null ==> next in Repr && next.Repr <= Repr && this !in next.Repr && next.Valid())
  }
  opaque ghost predicate OpaqueValid() reads this, Repr { Valid() }
}

iterator Linked(n: Node) reads n, n.Repr
  requires n.Valid()
  yield requires n.Valid()
  ensures n.Valid()
{
}

iterator LinkedOpaque(n: Node) yields (y: int)
  requires n.OpaqueValid()
  yield requires n.OpaqueValid()
  ensures n.OpaqueValid()
{
  yield 1;
}

ghost predicate {:axiom} Abstract(n: nat)

iterator LinkedAbstract(n: Node) reads n, n.Repr
  requires n.Valid() && Abstract(3)
  yield requires n.Valid()
  ensures n.Valid() && Abstract(3)
{
}

// The old state is not finished

iterator WasValid() ensures old(Valid()) { }

iterator Tautology() ensures Valid() || !Valid() { }

// A caller

method Caller() {
  var c := new C();
  var it := new Inc(c);
  var more := it.MoveNext();
  if !more {
    assert c.x == 1;
  }
}

method Loop() decreases * {
  var it := new Yields(4);
  while true
    invariant it.Valid() && fresh(it) && fresh(it._new)
    decreases *
  {
    var more := it.MoveNext();
    if !more {
      assert |it.ys| == 4;
      break;
    }
  }
}
