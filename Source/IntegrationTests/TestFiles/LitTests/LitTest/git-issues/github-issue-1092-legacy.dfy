// RUN: %testDafnyForEachResolver "%s" -- --legacy-finished-iterator-validity

// The option restores the unsound check of "ensures" clauses at the end of an iterator (issue 1092).

class C {
  var x: int
  constructor() ensures x == 0 { x := 0; }
}

iterator Inc(c: C)
  modifies c
  ensures c.x == old(c.x) + 1
  ensures Valid()
{
  c.x := c.x + 1;
}

method FalseProof() {
  var c := new C();
  var it := new Inc(c);
  var more := it.MoveNext();
  if !more {
    more := it.MoveNext();
    if !more {
      assert c.x == 2;
    }
  }
}
