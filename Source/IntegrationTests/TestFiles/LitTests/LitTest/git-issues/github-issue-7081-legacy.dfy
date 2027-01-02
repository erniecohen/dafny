// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

class C {
  var b: bool
  var x: int
}

function F(c: C): int
  requires c.b
  reads if c.b then {c} else {}
{
  c.x
}

method Read(c: C)
  requires !c.b
  modifies c
  ensures false
{
  c.b := true;
  c.x := 1;
  var v := F(c);
  c.x := 2;
  var w := F(c);
}
