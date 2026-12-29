// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The guess that "s" is empty turned the trigger "c in s" into "false", which Boogie rejects.

class Cell { var x: int }

method All() {
  ghost var s: iset<int> :| forall c: int :: c in s; // error: no guess is good enough
  assert 3 in s;
}

method EmptySet() {
  ghost var s: set<Cell> :| forall c: Cell :: c in s ==> c.x == 0;
  if c: Cell :| c in s {
    assert c.x == 0;
  }
}

method Two() {
  ghost var s: iset<int>, t: iset<int> :| (forall c: int :: c in s ==> c == 3) && t == s;
  assert 4 !in t;
  assert 3 !in t; // error
}

method Witness() {
  assert forall c: int :: c in (iset i: int | true);
  ghost var s: iset<int> :| s == (iset i: int | true) && forall c: int :: c in s;
}

method TwoTerms(t: set<int>) {
  ghost var s: set<int> :| forall c: int, d: int :: c in s && d in t ==> c < d;
}
