// See ../github-issue-849.dfy. Each "assert false" is a wrong proof with --legacy-opaque-block-frames.

class Node {
  var data: int
  var next: Node?
}

method Evil(c: Node)
  requires c.next != null && c.next != c
  modifies c
  ensures old(c.next).data == 5
{
  opaque
    modifies c, c.next  // error without the option
    ensures old(c.next).data == 5
  {
    c.next.data := 5;
    c.next := c;
  }
}

method UseEvil(c: Node, d: Node)
  requires c != d && c.next == d && d.data == 0
  modifies c
{
  Evil(c);
  assert false;
}

class Fields {
  const f: int
  const g: int

  constructor ()
    ensures f == 1 && g == 2  // error without the option
  {
    f := 1;
    g := 2;
    opaque { f := 2; }
  }
}
