// RUN: %exits-with 4 %verify --type-system-refresh --allow-axioms "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/866): an opaque block in a proof outside of a method crashed
// the verifier. Its body and its ensures clauses must be checked, and only the ensures clauses are known after it.

class Cell {
  var a: int
  ghost var x: int
}

lemma Square(n: int) ensures n * n >= 0 { }

// ----- blocks that verify

function InFunction(n: int): int {
  assert n * n >= 0 by {
    opaque ensures n * n >= 0 { Square(n); }
  }
  n
}

function InCalc(n: int): int {
  calc {
    n + n;
    { opaque ensures n + n == 2 * n { } }
    2 * n;
  }
  n
}

function Locals(n: int): int {
  assert n * n + 1 > 0 by {
    var y := 0;
    opaque ensures y > n * n { y := n * n + 1; Square(n); }
    assert y > n * n;
  }
  n
}

function Nested(n: int): int {
  assert true by {
    opaque ensures n * n >= 0 {
      opaque ensures n * n >= 0 { Square(n); }
    }
    assert n * n >= 0;
  }
  n
}

function Heap(c: Cell): int
  reads c
{
  var v := c.a;
  assert c.a == v by { opaque ensures c.a == v { } assert c.a == v; }
  v
}

twostate function InTwoState(c: Cell): int
  reads c
{
  assert true by { opaque ensures old(c.a) == old(c.a) { } }
  c.a
}

least predicate InLeast(n: int) {
  assert true by { opaque ensures n == n { } }
  n == 0 || InLeast(n - 1)
}

function InSpecification(n: int, ghost m: int := (assert true by { opaque { } } 0)): int
  requires assert true by { opaque ensures n == n { } } n > 0
  ensures assert true by { opaque ensures n == n { } } true
  decreases assert true by { opaque ensures n == n { } } n
{
  n
}

function InLambda(): int -> int {
  (n: int) => assert n * n >= 0 by { opaque ensures n * n >= 0 { Square(n); } } n
}

const InConstant: int := assert 1 < 2 by { opaque ensures 1 < 2 { } } 3
datatype InDefault = InDefault(n: int := assert 1 < 2 by { opaque ensures 1 < 2 { } } 3)
type InSubsetType = n: int | assert n * n >= 0 by { opaque ensures n * n >= 0 { Square(n); } } n > 0 witness 1
newtype InNewtype = n: int | n > 0 witness assert 1 < 2 by { opaque ensures 1 < 2 { } } 1

// ----- blocks and uses of them that must be rejected

function EnsuresIsChecked(n: int): int {
  assert true by {
    opaque ensures n > 0 { } // error: ensures might not hold
  }
  n
}

function FalseIsNotProved(n: int): int {
  assert true by {
    opaque ensures n * n >= 0 { Square(n); }
    assert false; // error
  }
  n
}

function FalseIsNotProvedInHeap(c: Cell): int
  reads c
{
  assert true by {
    opaque ensures c.a == c.a { }
    assert false; // error
  }
  c.a
}

function BodyIsHidden(n: int): int {
  assert true by {
    var y := 0;
    opaque ensures y > 0 { y := 2; }
    assert y > 0;
    assert y == 2; // error: only the ensures clause is known
  }
  n
}

function OldValueIsForgotten(n: int): int {
  assert true by {
    var y := 0;
    opaque { y := 2; }
    assert y == 0; // error
  }
  n
}

function BodyIsChecked(n: int): int {
  assert true by {
    opaque { assert n > 0; } // error
  }
  n
}

function EnsuresIsWellFormed(n: int): int {
  assert true by {
    opaque ensures 1 / n == 1 / n { } // error: division by zero
  }
  n
}

function ReadsAreChecked(c: Cell): int {
  assert true by {
    opaque ensures c.a == c.a { } // error: insufficient reads clause
  }
  0
}

const FalseConstant: int := assert true by { opaque { } assert false; } 3 // error
