// RUN: %exits-with 4 %verify --reads-clauses-on-methods "%s" > "%t"
// RUN: %exits-with 4 %verify --reads-clauses-on-methods --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --reads-clauses-on-methods --legacy-method-reads-checks "%s" >> "%t"
// RUN: %verify --reads-clauses-on-methods --allow-warnings "%S/Inputs/git-issue-840-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify --legacy-opaque-block-frames "%S/Inputs/git-issue-840-flag.dfy" >> "%t"
// RUN: %exits-with 4 %verify --reads-clauses-on-methods "%S/Inputs/git-issue-840-flag.dfy" >> "%t"
// RUN: %verify --reads-clauses-on-methods --legacy-method-reads-checks --legacy-opaque-block-frames "%S/Inputs/git-issue-840-flag.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/840): with --reads-clauses-on-methods, some
// parts of statements were not checked against the reads clause.  Each line marked "error" must be
// rejected.  The hidden --legacy-method-reads-checks accepts them again; the methods marked "control"
// fail with it too.  Inputs/git-issue-840-positive.dfy has the same statements under a sufficient
// reads clause, and Inputs/git-issue-840-flag.dfy has two checks that are also made without the flag.
// See also git-issue-6410.dfy and git-issue-6410a.dfy.

class Cell {
  var data: nat
  var next: Cell?
}

method ThreeDimensions(c: Cell)
  reads {}
{
  var a := new int[1, c.data, 2];  // error
}

method ThreeDimensionsInitializer(c: Cell)
  reads {}
{
  var a := new int[1, 2, 3]((_, _, _) reads c => c.data);  // error
}

// Only the cell for the last index is not in the reads clause
method SomeIndices(s: seq<Cell>)
  requires |s| == 2
  reads s[0]
{
  var a := new int[2](i requires 0 <= i < |s| reads if 0 <= i < |s| then {s[i]} else {} => s[i].data);  // error
}

method DisplayElement(c: Cell)
  reads {}
{
  var a := new int[] [0, c.data];  // error
}

class Holder {
  var a: array<int>
  constructor (c: Cell)
    reads {}
  {
    a := new int[c.data];  // error
  }
}

method DownLoop(c: Cell)
  reads {}
{
  for i := c.data downto 0 {}  // error
}

method WhileModifies(s: set<Cell>)
  reads {}
  modifies s
{
  while false
    modifies set x | x in s && x.data == 0  // error
  {}
}

method ModifyWithField(c: Cell, s: set<Cell>)
  reads {}
  modifies s
{
  modify (set x | x in s && x.data == 0)`data;  // error
}

method ModifyWithBody(s: set<Cell>)
  reads {}
  modifies s
{
  modify set x | x in s && x.data == 0 {}  // error
}

// Since issue 849, --legacy-method-reads-checks does not turn this check off
method OpaqueModifies(s: seq<Cell>, i: int)
  modifies set c | c in s
{
  opaque
    modifies {s[i]}  // error: index out of range
  {
  }
}

// The body of a function by method is a method body
function ByMethod(c: Cell): int
  reads {}
{
  0
} by method {
  for i := 0 to c.data {}  // error
  return 0;
}

method Control(c: Cell)
  reads c
{
  var a := new int[c.data](_ reads c => c.data);
  for i := 0 to c.data {}
  assert false;  // control
}

method ControlOpaque(c: Cell)
  reads c, c.next
  modifies c, c.next
{
  opaque
    modifies c.next
  {
  }
  assert false;  // control
}
