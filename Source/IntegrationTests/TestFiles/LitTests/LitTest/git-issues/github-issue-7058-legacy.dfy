// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong: they assume that the clauses are well-formed, which here is a
// contradiction, before the check that makes them so

function F(x: int): nat
  requires 0 < x
{
  if 0 < x then 0 else F(x) + 1
}

function Objects(n: nat): set<object> { {} }

method Modifies(x: int)
  requires 0 < x
  modifies Objects(F(x))
{
}

method ModifiesCaller()
  ensures false
{
  Modifies(0);
}

method Decreases(x: int)
  requires 0 < x
  ensures false
  decreases F(x), x
{
  Decreases(0);
}

method LoopDecreases()
  ensures false
{
  var x := 1;
  while 0 < x
    invariant 0 < x
    decreases F(x), x
  {
    x := 0;
  }
}
