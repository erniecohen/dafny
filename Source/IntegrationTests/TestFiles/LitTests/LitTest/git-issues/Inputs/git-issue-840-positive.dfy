// See ../git-issue-840.dfy.  Each reads clause suffices, so everything verifies.

class Cell {
  var data: nat
  var next: Cell?
}

function GetArrow(c: Cell): int -> int
  reads c
{
  _ => 0
}

method Allocations(c: Cell)
  reads c
{
  var init := (_: int) reads c => c.data;
  var a := new int[c.data](init);
  var b := new int[2, c.data]((_, _) reads c => c.data);
  var d := new int[1, c.data, 2]((_, _, _) reads c => c.data);
  var e := new int[5](GetArrow(c));
  var f := new int[] [0, c.data];
}

method SomeIndices(s: seq<Cell>)
  requires |s| == 2
  reads s[0]
{
  var a := new int[1](i requires 0 <= i < |s| reads if 0 <= i < |s| then {s[i]} else {} => s[i].data);
}

method AllIndices(s: seq<Cell>)
  reads s
{
  var a := new int[|s|](i requires 0 <= i < |s| reads if 0 <= i < |s| then {s[i]} else {} => s[i].data);
}

// A function that reads nothing needs no reads clause
method TotalFunctions(n: nat, f: nat -> int)
  reads {}
{
  var a := new int[n](f);
  var b := new int[n, n]((i, j) => i);
  var s := seq(n, f);
}

// Nor does an object that the method allocates
method FreshObject()
  reads {}
{
  var c := new Cell;
  var a := new int[c.data](_ reads c => c.data);
  for i := 0 to c.data {}
}

method Loops(c: Cell)
  reads c
  decreases *
{
  for i := 0 to c.data {}
  for i := c.data downto 0 {}
  for i := c.data to * {}
}

method Frames(c: Cell, s: set<Cell>)
  reads s
  modifies s
{
  modify set x | x in s && x.data == 0;
  modify (set x | x in s && x.data == 0)`data;
  modify set x | x in s && x.data == 0 {}
  for i := 0 to 1
    modifies set x | x in s && x.data == 0
  {
  }
  while false
    modifies set x | x in s && x.data == 0
  {
  }
  opaque
    modifies set x | x in s && x.data == 0
  {
  }
}

method OpaqueInRange(s: seq<Cell>, i: int)
  requires 0 <= i < |s|
  reads {}
  modifies set c | c in s
{
  opaque
    modifies {s[i]}
  {
  }
}

// The default, reads *, permits everything
method Default(c: Cell, s: set<Cell>)
  modifies s
{
  var a := new int[c.data](_ reads c => c.data);
  for i := 0 to c.data {}
  modify set x | x in s && x.data == 0;
}

function ByMethod(c: Cell): int
  reads c
{
  0
} by method {
  for i := 0 to c.data {}
  return 0;
}
