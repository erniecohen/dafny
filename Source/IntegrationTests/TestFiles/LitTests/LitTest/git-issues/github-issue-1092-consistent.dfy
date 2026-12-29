// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --consistent-obligation-checks

// With this option, the "ensures" clauses are checked by assertions at the end of the body (issue 1092).

class Node {
  ghost var Repr: set<object>
  ghost predicate Valid() reads this, Repr { this in Repr }
}

iterator StillValid() ensures Valid() { } // error

iterator Unchanged() ensures unchanged(this) { } // error

iterator Vacuous() ensures false { } // error

iterator OtherObject(n: Node) yields (y: int)
  requires n.Valid()
  yield requires n.Valid()
  ensures n.Valid() && |ys| == old(|ys|)
{
  yield 1;
}

iterator UnchangedOther(n: Node) ensures unchanged(n) { }
