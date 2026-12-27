// See ../github-issue-849.dfy. These verify.

class Node {
  var data: int
  var next: Node?
  constructor () {}
}

method HeapInClause(c: Node)
  requires c.next != null && c.next != c
  modifies c, c.next
{
  opaque
    modifies c, c.next
    ensures old(c.next).data == 5 && c.next == c
  {
    c.next.data := 5;
    c.next := c;
  }
  assert old(c.next).data == 5;
}

// After the body, c.next is not in the method's clause, which the old check rejected
method ClauseShrinks(c: Node, d: Node)
  requires c != d
  modifies c
{
  c.next := c;
  opaque
    modifies c.next
    ensures c.next == d
  {
    c.next := d;
  }
  assert d.data == old(d.data);
}

method LocalInClause(c: Node, d: Node)
  requires c != d
  modifies c
{
  var x := c;
  opaque
    modifies x
    ensures c.data == 5 && x == d
  {
    x.data := 5;
    x := d;
  }
  assert d.data == old(d.data) && c.data == 5;
}

method Nested(c: Node, d: Node)
  requires c != d && c.next == d
  modifies c, d
{
  opaque
    modifies c, c.next
    ensures c.data == 5
  {
    c.next := null;
    opaque
      modifies c
      ensures c.data == 5
    {
      c.data := 5;
    }
  }
}

method Empty(c: Node)
{
  opaque
    modifies {}
  {
    var n := new Node();
    n.data := 5;
  }
  assert c.data == old(c.data);
}

class Fields {
  var f: int
  var g: nat
  constructor (n: nat)
    ensures f == 1
  {
    f := 1;
    g := 2;
    opaque modifies {} { g := n; }  // f is not assigned, so it keeps its value
    new;
    assert g >= 0;
    f := 3;
    opaque modifies this ensures f == 1 { f := 1; }  // after "new;", the fields are in the heap
  }
}
