// RUN: %testDafnyForEachResolver "%s" -- --legacy-label-state

// The old, unsound rule: the revealed assertion uses the current value of an out-parameter

method M() returns (r: int)
  ensures false
{
  r := 0;
  assert L: r == 0;
  r := 1;
  reveal L;
}

// The old, unsound rule: "old" denotes the state of the revealed assertion

class Cell {
  var f: int
}

method Old(c: Cell)
  requires c.f == 0
  modifies c
  ensures false
{
  c.f := 1;
  assert L: old(c.f) == 0;
  reveal L;
}
