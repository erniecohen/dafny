// RUN: %testDafnyForEachResolver "%s" -- --legacy-iterator-ensures-state

// The option restores the unsound check of "ensures" clauses at the end of an iterator (issue 884).

class C {
  var f: int
  constructor() ensures f == 0 { f := 0; }
}

iterator FalseProof(c: C) yields (y: int)
  modifies c
  requires c.f == 0
  yield ensures c.f == 1
  ensures old(c.f) == 0
{
  c.f := 1;
  yield 1;
}

method FalseProofCaller() {
  var c := new C();
  var i := new FalseProof(c);
  var more := i.MoveNext();
  if more {
    more := i.MoveNext();
    if !more {
      assert false;
    }
  }
}
