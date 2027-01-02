// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The result of a function is allocated in a heap only if the arguments are

class Cell {
  var next: Cell?

  constructor () {
    next := null;
  }

  function Self(): Cell
    reads {}
  {
    this
  }
}

function Id(c: Cell): Cell
  reads {}
{
  c
}

function Cells(c: Cell): seq<Cell>
  reads {}
{
  [c]
}

function Generic<X>(x: X): X
  reads {}
{
  x
}

twostate function OldNext(c: Cell): Cell? {
  old(c.next)
}

method Static()
  ensures false
{
  var c := new Cell();
  var r := Id(c);
  assert old(allocated(c)); // error
}

method Collection()
  ensures false
{
  var c := new Cell();
  var s := Cells(c);
  assert old(allocated(c)); // error
}

method Instance()
  ensures false
{
  var c := new Cell();
  var r := c.Self();
  assert old(allocated(c)); // error
}

method Boxed()
  ensures false
{
  var c := new Cell();
  var r := Generic(c);
  assert old(allocated(c)); // error
}

method Valid(c: Cell)
  modifies c
{
  var d := new Cell();
  assert allocated(Id(c)) && old(allocated(Id(c)));
  assert allocated(Cells(d)) && allocated(d.Self());
  c.next := d;
  label L:
  assert allocated(OldNext@L(c));
  var e := new Cell();
  assert allocated(OldNext@L(c)) && allocated(Id(d));
}

function Opaque(c: Cell): Cell?
  reads c

method ValidOpaque(c: Cell)
  modifies c
{
  var r := Opaque(c);
  assert allocated(r);
  var d := new Cell();
  c.next := d;
  assert d != r;
  var s := Opaque(c);
  assert allocated(s);
  var e := new Cell();
  assert e != s;
}
