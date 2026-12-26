// See ../git-issue-840.dfy.  Both checks are always made, as upstream does (its git-issue-6410b.dfy):
// the first since issue 867, unless --legacy-method-reads-checks is given, and the second since
// issue 849, unless --legacy-opaque-block-frames is given.

class Cell { var data: nat }

function ForBoundInFunction(c: Cell): int {
  assert true by {
    for i := 0 to c.data {}  // error: insufficient reads clause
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
