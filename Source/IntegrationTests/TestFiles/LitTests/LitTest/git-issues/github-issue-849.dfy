// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-opaque-block-frames "%s" >> "%t"
// RUN: %verify --allow-warnings "%S/Inputs/github-issue-849-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-849-false.dfy" >> "%t"
// RUN: %verify --legacy-opaque-block-frames "%S/Inputs/github-issue-849-false.dfy" >> "%t"
// RUN: %exits-with 4 %verify --show-proof-obligation-expressions "%S/Inputs/github-issue-849-false.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%S/Inputs/github-issue-849-old.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// An opaque block's modifies clause is checked in the state before the block
// (https://github.com/erniecohen/dafny/issues/849), and for well-formedness, and the fields that the block assigns
// before "new;" are forgotten after it (https://github.com/erniecohen/dafny/issues/864).

class Node {
  var data: int
  var next: Node?
}

// The clause depends on the heap, which the body changes
method HeapInClause(c: Node)
  requires c.next != null && c.next != c
  modifies c
{
  opaque
    modifies c, c.next  // error: c.next is not in the method's clause
  {
    c.next.data := 5;
    c.next := c;
  }
}

// The clause depends on a local variable, which the body changes
method LocalInClause(c: Node, d: Node)
  requires c != d
  modifies c
{
  var x := d;
  opaque
    modifies x  // error: x is d
  {
    x.data := 5;
    x := c;
  }
}

// The inner block's clause is compared with the outer block's
method Nested(c: Node)
  requires c.next != null && c.next != c
  modifies c, c.next
{
  opaque
    modifies c
  {
    opaque
      modifies c, c.next  // error: c.next is not in the outer block's clause
    {
      c.next.data := 5;
      c.next := c;
    }
  }
}

method InLoop(c: Node, d: Node)
  requires c != d
  modifies c, d
{
  var i := 0;
  while i < 2
    modifies c
  {
    var x := d;
    opaque
      modifies x  // error: d is not in the loop's clause
    {
      x.data := 5;
      x := c;
    }
    i := i + 1;
  }
}

method DivisionByZero(s: set<Node>, i: int)
  modifies s
{
  opaque
    modifies if 10 / i == 1 then s else {}  // error: division by zero
  {
  }
}

method Unassigned(c: Node)
  modifies c
{
  var x: Node;
  opaque
    modifies x  // error: x is not assigned
  {
    x := c;
  }
}

class Fields {
  var f: int
  const g: int

  constructor Assign()
    ensures f == 1  // error
  {
    f := 1;
    opaque { this.f := 2; }
    new;
  }

  constructor NestedStatements(b: bool)
    ensures g == 1  // error
  {
    g := 1;
    opaque {
      if b { g := 3; }
    }
  }

  constructor Read()
    ensures g == 1  // error
  {
    f := 1;
    opaque { f := 2; }
    g := f;
  }

  // Control: a loop always forgot the fields that it assigns
  constructor Loop()
    ensures f == 1  // error
  {
    f := 1;
    var i := 0;
    while i < 9 { f := 9; i := i + 1; }
    new;
  }
}

method Control(c: Node, d: Node)
  requires c != d
  modifies c
{
  opaque
    modifies c
  {
    c.data := 5;
  }
  assert d.data == old(d.data);
  assert c.data == old(c.data);  // error: control
}
