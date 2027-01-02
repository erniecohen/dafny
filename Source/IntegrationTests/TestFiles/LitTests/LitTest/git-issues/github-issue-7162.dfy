// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// In a default value, "old" is the previous state of the call, and the arguments are values of the current state

class Cell {
  var data: int
  var next: Cell?

  constructor () { }

  twostate function Previous(x: int := old(data)): int { x }
}

twostate predicate WasAllocated(new c: Cell, y: bool := old(allocated(c))) { y }

method Label() {
  var c := new Cell();
  label L:
  assert WasAllocated@L(c);
  assert !WasAllocated(c);
  assert !WasAllocated@L(c); // error: c is allocated at L
}

twostate lemma SameData(c: Cell, x: int := old(c.data))
  requires x == old(c.data)
{
}

twostate predicate Unchanged(c: Cell, y: bool := unchanged(c)) reads c { y }
twostate predicate Fresh(new c: Cell, y: bool := fresh(c)) { y }
twostate function CallsPrevious(c: Cell, y: int := c.Previous()): int { y }
twostate function Add(c: Cell, x: int, y: int := old(c.data + x)): int { y }
twostate function AddSuchThat(c: Cell, x: int, y: int := old(var z :| z == c.data + x; z)): int { y }
twostate function SuchThatAdd(c: Cell, x: int, y: int := var z :| z == old(c.data) + x; z): int { y }
twostate function Above(x: int, y: int := var z :| z == x + 1; z): int { y }
twostate function AbovePrevious(c: Cell, y: int := Above(old(c.data))): int { y }
twostate function Chain(c: Cell, x: int := c.data, y: int := old(c.data + x)): int reads c { y }

method Labels(c: Cell)
  modifies c
{
  var d := new Cell();
  c.data := 1;
  label L:
  assert Unchanged@L(c) && !Fresh@L(d);
  c.data := 2;
  SameData@L(c);
  assert c.Previous@L() == 1;
  assert CallsPrevious@L(c) == 1;
  assert Add@L(c, c.data) == 3;
  assert AddSuchThat@L(c, c.data) == 3;
  assert SuchThatAdd@L(c, c.data) == 3;
  assert Chain@L(c) == 3;
  assert AbovePrevious@L(c) == 2;
  assert c.Previous@L() == old(c.data); // error: the previous state is the one at L
}

method Arguments(c: Cell, d: Cell)
  requires c.data == 0 && d.data == 5
  modifies c
{
  c.data := 1;
  c.next := d;
  assert Add(c, c.data) == 1;
  assert AddSuchThat(c, c.data) == 1;
  assert SuchThatAdd(c, c.data) == 1;
  assert c.next.Previous() == 5;
  assert Add(c, c.data) == 0; // error: the argument is evaluated in the current state
}

// The same for the arguments in the body of a two-state function

twostate predicate Was(c: Cell, x: int) { old(c.data == x) }

method Body(c: Cell)
  requires c.data == 7
  modifies c
{
  c.data := 8;
  assert !Was(c, c.data);
  assert Was(c, c.data - 1);
  assert Was(c, c.data); // error: c.data was not 8
}

class Receiver {
  var data: int
  var next: Receiver?

  twostate predicate Was(x: int) { old(data) == x }
}

method BodyReceiver(c: Receiver, d: Receiver, e: Receiver)
  requires c.next == d && d.data == 1 && e.data == 2 && c != d && c != e
  modifies c
{
  c.next := e;
  assert c.next.Was(2);
  assert c.next.Was(1); // error: c.next is e
}
