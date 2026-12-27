// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings "%S/Inputs/github-issue-857-statement.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/857): the label of a precondition was accepted where
// the label of a statement is expected, and the verifier then crashed, because no heap is recorded for it.

module OldUses {
  class Cell {
    var data: int
  }

  method Method(c: Cell)
    requires R: true
  {
    assert old@R(c.data) == old(c.data); // error
  }

  lemma Lemma(c: Cell)
    requires R: c.data == 0
  {
    assert old@R(c.data) == 0; // error
  }

  class Constructed {
    constructor (c: Cell)
      requires R: true
    {
      assert old@R(c.data) == c.data; // error
    }
  }

  twostate lemma TwoState(c: Cell)
    requires R: true
  {
    assert old@R(c.data) == old(c.data); // error
  }

  iterator Iterator(c: Cell)
    requires R: true
  {
    assert old@R(c.data) == c.data; // error
  }

  function ByMethod(c: Cell): int
    requires R: true
  {
    0
  } by method {
    assert old@R(c.data) == c.data; // error
    return 0;
  }

  method Nested(c: Cell, s: set<Cell>)
    requires R: c in s
  {
    assert old@R(var x := c.data; x) == c.data; // error
    assert forall d <- s :: old@R(d.data) == d.data; // error
    assert old@R(allocated(c)); // error
  }
}

// These errors are found in an earlier phase, so they are in a module of their own
module OtherUses {
  class Cell {
    var data: int
  }

  twostate predicate Same(c: Cell)
    reads c
  {
    old(c.data) == c.data
  }

  twostate lemma SameLemma(c: Cell) {}

  method Method(c: Cell, d: Cell)
    requires R: true
  {
    assert unchanged@R(c); // error
    assert !fresh@R(d); // error
    assert Same@R(c); // error
    SameLemma@R(c); // error
  }
}
