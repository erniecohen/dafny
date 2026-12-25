// See ../git-issue-840.dfy.  Upstream makes both checks always (its git-issue-6410b.dfy);
// here they need --reads-clauses-on-methods, without which nothing changes.

class Cell { var data: nat }

function ForBoundInFunction(c: Cell): int {
  assert true by {
    for i := 0 to c.data {}  // error with the flag: insufficient reads clause
  }
  0
}

method OpaqueModifies(s: set<Cell>, i: int)
  modifies s
{
  opaque
    modifies if 10 / i == 1 then s else {}  // error with the flag: division by zero
  {
  }
}
