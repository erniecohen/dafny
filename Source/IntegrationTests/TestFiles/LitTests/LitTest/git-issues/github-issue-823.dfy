// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %run --allow-deprecation "%S/Inputs/github-issue-823-positive.dfy" >> "%t"
// RUN: %verify --allow-deprecation --legacy-lost-refined-labels "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/823): a statement that merged a skeleton with an
// inherited statement lost the inherited label, so the refining module could declare the label again
// at another place, and old@L in the inherited code then referred to that place.  The merged statement
// now keeps the labels of both, and the second label is an error.  The hidden
// --legacy-lost-refined-labels restores the old, unsound rule, under which this file verifies.

module X {
  lemma Lem(a: int, b: int)
    requires b == a + 1
    ensures b - a == 1
  { }
}

abstract module A {
  import opened X
  class C {
    var f: int
  }
  method Block(c: C) modifies c {
    label L: {
      c.f := c.f + 1;
    }
    Lem(old@L(c.f), c.f);
  }
  method If(c: C) modifies c {
    label L: if true { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
  method IfStar(c: C) modifies c {
    label L: if * { c.f := c.f + 1; } else { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
  method While(c: C) modifies c {
    var n := c.f + 1;
    label L: while c.f < n
      invariant c.f <= n
    { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
}

// Each postcondition is wrong, since the inherited body increments c.f.
module B refines A {
  method Block... ensures c.f == old(c.f) {
    label L: { }
    label L: if true { } // error: label L is already declared
  }
  method If... ensures c.f == old(c.f) {
    if ... { }
    label L: if true { } // error
  }
  method IfStar... ensures c.f == old(c.f) {
    if true { } else { }
    label L: if true { } // error
  }
  method While... ensures c.f == old(c.f) {
    ...;
    while ... { }
    label L: if true { } // error
  }
}

// The label of an assertion is kept too, so that "reveal L" cannot be made to refer to another assertion.
abstract module AssertA {
  predicate P()
  predicate Q()
  method M() requires P() && Q() {
    assert L: P();
    assert P() by { reveal L; }
  }
}
module AssertB refines AssertA {
  method M... {
    assert ...;
    assert L: Q(); // error: label L is already declared
  }
}
