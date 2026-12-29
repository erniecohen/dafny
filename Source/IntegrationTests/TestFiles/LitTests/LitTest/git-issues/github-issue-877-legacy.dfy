// RUN: %testDafnyForEachResolver "%s" -- --legacy-old-in-new-heap

ghost predicate P(b: bool)
  requires b
  ensures b
{ true }

class Cell {
  ghost var f: int
}

// The old, unsound rule: "old" denotes the current state in the check of a lambda expression

ghost method Lambda(c: Cell)
  requires c.f == 0
  modifies c
  ensures false
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(old(c.f) == 1);
  var _ := g();
}

// The old, unsound rule: "old" denotes the state before the statement in the updates of a forall statement

ghost method Forall(c: Cell)
  requires c.f == 0
  modifies c
  ensures c.f == 1
{
  c.f := 1;
  forall i: Cell | i in {c} && old(i.f) == 0 {
    i.f := 5;
  }
}
