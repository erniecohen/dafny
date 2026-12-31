// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A function, a constant and a type clause cannot change the heap, so neither can a loop in one of them.
// With --additional-axioms, only the assertions marked "error" fail.

class Cell {
  ghost var data: int
}

lemma Nothing() {}
lemma NeedsZero(c: Cell)
  requires c.data == 0
{}

function Reported(c: Cell): int
  reads c
  requires c.data == 0
{
  assert true by {
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert c.data == 0;
    assert false; // error
  }
  0
}

function WithoutBody(c: Cell): int
  reads c
  requires c.data == 0
{
  assert true by {
    var i := 0;
    while i < 1
      invariant c.data == c.data
    assert c.data == 0;
    assert false; // error
  }
  0
}

function OtherLoops(c: Cell): int
  reads c
  requires c.data == 0
{
  assert true by {
    for i := 0 to 3 {
      var j := 0;
      while
        decreases 3 - j
        case j < 3 =>
          forall k: int { Nothing(); }
          j := j + 1;
      assert c.data == 0;
    }
    assert c.data == 0;
    assert false; // error
  }
  0
}

function InsideTheLoop(c: Cell): int
  reads c
  requires c.data == 0
{
  assert true by {
    var i := 0;
    while i < 2 {
      assert c.data == 0;
      Nothing();
      i := i + 1;
      assert i != 2; // error
    }
  }
  0
}

// Inside "old", the precondition of a lemma is about the old heap.

twostate function InOld(c: Cell): int
  reads c
  requires old(c.data) == 0
{
  assert old(
    assert true by {
      var i := 0;
      while i < 2 {
        NeedsZero(c);
        i := i + 1;
      }
      NeedsZero(c);
      assert false; // error
    }
    true);
  0
}

// A constant and a type clause may not read a field, but may call a function that depends on the heap.

ghost function {:axiom} Sum(s: set<Cell>): int
  reads s

const Constant: int :=
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0

class WithConstant {
  const Field: int :=
    assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
    0
}

newtype Newtype = x: int |
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0 <= x
  witness
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0

type Subset = x: int |
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0 <= x
  witness *

type GhostWitness = x: int | 0 <= x
  ghost witness
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0

datatype DefaultOfConstructor = Make(value: int :=
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0)

function DefaultOfFunction(value: int :=
  assert true by {
    var before := Sum({});
    var i := 0;
    while i < 1 {
      Nothing();
      i := i + 1;
    }
    assert Sum({}) == before;
    assert false; // error
  }
  0): int
{
  value
}
