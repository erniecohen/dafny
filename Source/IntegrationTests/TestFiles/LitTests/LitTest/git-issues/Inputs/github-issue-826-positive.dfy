// The bodies of github-issue-826.dfy with postconditions that hold.

iterator Empty()
  ensures true
{ }

iterator Outs(n: int) yields (x: int)
  requires n == 0
  ensures |xs| == n
{ }

iterator Local() yields (x: int)
  ensures xs == []
{ var y: int; }

iterator GhostLocal(n: nat)
  ensures n + 1 > 0
{ ghost var y := 3; }

iterator Block(n: nat)
  ensures n >= 0
{ { } }

// A client uses a postcondition that the iterator establishes.
method Client() {
  var it := new Outs(0);
  var more := it.MoveNext();
  if !more {
    assert it.xs == [];
  }
}
