// See ../git-issue-840.dfy.  Upstream makes both checks always (its git-issue-6410b.dfy);
// here the first needs --reads-clauses-on-methods.  Since issue 849 the second is made without it too,
// unless --legacy-opaque-block-frames is given.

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
    modifies if 10 / i == 1 then s else {}  // error: division by zero
  {
  }
}
