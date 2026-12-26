// RUN: %exits-with 4 %verify --allow-deprecation "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-deprecation --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %verify --allow-deprecation --legacy-refinement-allocation "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/902: a refining module may add statements that allocate objects, or that
// change the _new field of an iterator. Then the inherited code is checked again. Before, each "assert false" here was
// provable.

module A {
  class C {
    var d: int
    constructor () {}
  }

  method Assertion() {
    assert true;
    assert forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c));
  }

  method AssertionBeforeCall() {
    assert true;
    assert forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c));
  }

  method Postcondition()
    ensures forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c))
  {
    assert true;
  }

  iterator Shrink() yields (x: int) {
    var c := new C();
    assert true;
    assert c in _new;
  }

  iterator Allocate() yields (x: int) {
    assert true;
    assert _new == {};
  }

  iterator YieldEnsures() yields (x: int)
    yield ensures _new == {}
  {
    assert true;
    yield 3;
  }

  iterator Ensures() yields (x: int)
    ensures _new == {}
  {
    assert true;
  }

  // Positive controls
  method StillHolds(n: nat) returns (r: C?)
    ensures n > 0 ==> r != null
  {
    var i := 0;
    r := null;
    while i < n
      invariant i <= n && (i > 0 ==> r != null)
    {
      r := new C();
      i := i + 1;
    }
    assert true;
  }

  iterator StillHoldsInIterator() yields (x: int)
    yield ensures |xs| == 1
    ensures |xs| == 1
  {
    assert true;
    yield 3;
    assert |xs| == 1;
  }
}

module B refines A {
  method Assertion ... {
    assert ...;
    var c: C? := new C();
    assert allocated(c);
    ...; // error
    assert false;
  }

  method AssertionBeforeCall ... {
    assert ...;
    var c: C? := Make();
    assert allocated(c);
    ...; // error
    assert false;
  }

  method Make() returns (c: C)
    ensures fresh(c)
  {
    c := new C();
  }

  method Postcondition ... {
    ...;
    var c := new C(); // error
  }

  iterator Shrink ... {
    ...;
    assert ...;
    _new := {};
    ...; // error
    assert false;
  }

  iterator Allocate ... {
    assert ...;
    var c := new C();
    assert c in _new;
    ...; // error
    assert false;
  }

  iterator YieldEnsures ... {
    assert ...;
    var c := new C();
    ...; // error
  }

  iterator Ensures ... {
    ...;
    var c := new int[3]; // error
    assert c in _new;
  }

  method StillHolds ... {
    ...;
    assert ...;
    var c := new C();
  }

  iterator StillHoldsInIterator ... {
    assert ...;
    var c := new C();
    ...;
  }
}

// The code that B adds is inherited here, and B has checked it. So nothing is checked again.
module D refines B {
  method Assertion ... {
    ...;
    assert true;
  }
}
