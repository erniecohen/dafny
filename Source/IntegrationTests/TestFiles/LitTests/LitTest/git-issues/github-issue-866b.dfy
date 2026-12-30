// RUN: %exits-with 2 %verify --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/866): an opaque block in a proof in a function can neither change
// an object nor allocate one, as is the case for every other statement there.

class Cell {
  ghost var x: int
}

function Assigns(c: Cell): int {
  assert true by {
    opaque { c.x := 1; } // error
  }
  0
}

function AssignsWithoutBlock(c: Cell): int {
  assert true by {
    c.x := 1; // error
  }
  0
}

function Allocates(): int {
  assert true by {
    opaque { var c := new Cell; } // error
  }
  0
}

function Modifies(c: Cell): int {
  assert true by {
    opaque { modify c; } // error
  }
  0
}

function Loops(c: Cell): int {
  assert true by {
    opaque {
      var i := 0;
      while i < 3
        modifies c // error
        decreases 3 - i
      {
        i := i + 1;
      }
    }
  }
  0
}
