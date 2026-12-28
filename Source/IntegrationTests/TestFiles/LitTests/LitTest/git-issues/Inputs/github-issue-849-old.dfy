// See ../github-issue-849.dfy. "old" and labels in an opaque block's modifies clause denote the same
// states as elsewhere. Only the legacy resolver allows them there.

class Node {
  var data: int
  var next: Node?
}

method OldInClause(c: Node, d: Node)
  requires c.next != null && c.next != c && c.next != d && c != d
  modifies c, d
{
  c.next := d;
  label L:
  c.next := c;
  opaque
    modifies old@L(c.next)
  {
    d.data := 5;
  }
  opaque
    modifies old(c.next)  // error: this is not d
  {
  }
}

method OldInClausePositive(c: Node, d: Node)
  requires c != d
  modifies c, d
{
  var e := c.next;
  c.next := d;
  label L:
  c.next := null;
  opaque
    modifies old@L(c.next)
    ensures d.data == 5
  {
    d.data := 5;
  }
  assert c.next == null && old@L(c.next) == d;
}
