// RUN: %exits-with 2 %verify --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/866): a proof outside of a method has no frame that the modifies
// clause of an opaque block could be checked against, and no statement in it may change the heap.

class Cell {
  ghost var x: int
}

function InFunction(c: Cell): int {
  assert true by {
    opaque modifies c { } // error
  }
  0
}

function InCalc(c: Cell): int {
  calc {
    1;
    { opaque modifies {c} { } } // error
    1;
  }
  0
}

function InSpecification(c: Cell): int
  requires assert true by { opaque modifies c { } } true // error
{
  0
}

const InConstant: int := assert true by { var c: Cell? := null; opaque modifies c { } } 3 // error
datatype InDefault = InDefault(n: int := assert true by { var c: Cell? := null; opaque modifies c { } } 3) // error
type InSubsetType = n: int | assert true by { var c: Cell? := null; opaque modifies c { } } n > 0 witness 1 // error

// In a method, the clause is checked against the frame of the method.
method InMethod(c: Cell) modifies c {
  assert true by { opaque modifies c { } }
}
function ByMethod(n: int): int {
  n
} by method {
  var c: Cell? := null;
  assert true by { opaque modifies c { } }
  return n;
}
