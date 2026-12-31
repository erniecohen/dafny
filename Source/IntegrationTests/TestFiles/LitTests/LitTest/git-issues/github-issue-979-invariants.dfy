// RUN: %exits-with 2 %verify --type-system-refresh --general-traits=datatype --member-invariants --refinement-extends "%s" > "%t"
// RUN: %verify --type-system-refresh --general-traits=datatype --member-invariants "%S/Inputs/github-issue-979-invariants-accepted.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants "%S/Inputs/github-issue-979-invariants-control.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/979): a module that replaces another could add an invariant to
// a type of that module.  Its clients were verified with the original type, so they construct values that break the
// invariant, and in the compiled program the replacement relies on it.

// The issue's program: Use divides by zero.
replaceable module A {
  datatype D = D(f: int, g: int)
  method Use(d: D) { }
}
module B replaces A {
  datatype D ... { invariant f > 0 witness D(1, 1) } // error
  method Use(d: D) { assert d.f > 0; print 10 / d.f, "\n"; }
}
module C { import A
  method M() { A.Use(A.D(0, 0)); }
}

// A type that has invariants already.
replaceable module More {
  class K { var x: int invariant true constructor() { x := 0; } }
}
module MoreImpl replaces More {
  class K ... { invariant 0 <= 1 } // error
}

// An invariant of an added parent.
replaceable module Parent {
  trait T extends object { }
}
module ParentImpl replaces Parent {
  trait P extends object { const c: int invariant c > 0 }
  trait T ... extends P { } // error
}

// The clients rely on the witness, too.
replaceable module Witness {
  datatype D = D(f: int) { invariant f > 0 witness D(1) }
}
module WitnessImpl replaces Witness {
  datatype D ... { ghost witness D(2) } // error
}
