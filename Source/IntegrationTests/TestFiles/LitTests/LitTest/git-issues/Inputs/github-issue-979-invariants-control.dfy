// A control for github-issue-979-invariants.dfy: with the invariant in a plain module, the client is rejected.
module A {
  datatype D = D(f: int, g: int) { invariant f > 0 witness D(1, 1) }
  method Use(d: D) { assert d.f > 0; print 10 / d.f, "\n"; }
}
module C { import A
  method M() { A.Use(A.D(0, 0)); } // error
}
