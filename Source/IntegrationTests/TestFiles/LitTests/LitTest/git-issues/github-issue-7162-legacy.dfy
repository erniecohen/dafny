// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

class Cell {
  var data: int
  constructor () { }
}

twostate predicate WasAllocated(c: Cell, y: bool := old(allocated(c))) { y }

method Label()
{
  var c := new Cell();
  label L:
  assert !WasAllocated@L(c);
}

twostate predicate Was(c: Cell, x: int) { old(c.data == x) }

method Body(c: Cell)
  requires c.data == 7
  modifies c
  ensures false
{
  c.data := 8;
  assert Was(c, c.data);
  ghost var x := c.data;
  assert !Was(c, x);
}
