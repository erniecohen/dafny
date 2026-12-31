// See ../github-issue-1083.dfy.  What is assigned before an opaque block is assigned after it.

type Big = x: int | 5 < x witness *

method AssignedBefore() returns (r: Big) {
  var x: Big := 6;
  opaque { x := 7; }
  r := x;
  assert r > 5;
}

method DeclaredThenAssigned(c: bool) returns (r: Big) {
  var x: Big;
  x := 6;
  opaque {
    if c { x := 7; }
  }
  r := x;
}

method AssignedOnOnePathBefore(c: bool) returns (r: int) {
  var x: int;
  if c { x := 1; }
  opaque { x := 2; }
  r := if c then x else 0;
}

method AssignedByBlock(t: int) returns (x: int, y: int)
  ensures x == y == t
{
  opaque ensures x == t { x := t; }
  y := x;
}

method NotTouched() {
  ghost var x: int;
  ghost var y: int;
  ghost var before := assigned(x);
  opaque ensures y == 5 { y := 5; }
  assert assigned(x) == before;
}

method DeclaredInside(t: int) returns (r: int)
  ensures r == t
{
  opaque ensures r == t {
    var x: int;
    opaque ensures x == t { x := t; }
    r := x;
  }
}

method Loops(n: nat) returns (r: Big) {
  var x: Big;
  x := 6;
  var i := 0;
  while i < n
    invariant i <= n
  {
    opaque { x := 7; }
    opaque ensures x == 8 { opaque { x := 9; } x := 8; }
    i := i + 1;
  }
  r := x;
}

class Field {
  const f: Big
  var g: Big

  constructor (c: bool) {
    f := 6;
    if c { g := 6; }
    opaque ensures assigned(g) { f, g := 7, 8; }
    new;
    assert f > 5 && g > 5;
  }

  constructor InLoops(n: nat) {
    f := 6;
    g := 6;
    for i := 0 to n {
      opaque { f := 7; }
      var j := 0;
      while j < n {
        opaque { opaque { g := 7; } }
        j := j + 1;
      }
    }
    new;
  }
}
