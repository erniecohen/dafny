// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The bounds of a "for" loop in a proof inside a function are checked against the function's reads clause, as every other
// expression in the proof is.

class Cell {
  var data: nat
  const size: nat
  ghost function Data(): nat reads this { data }
}

function Up(c: Cell): int {
  assert true by {
    for i := 0 to c.data { } // error: insufficient reads
  }
  0
}

function Lower(c: Cell): int {
  assert true by {
    for i := 0 * c.data to 5 { } // error: insufficient reads
  }
  0
}

function Down(c: Cell, n: nat): int {
  assert true by {
    for i := n + c.data downto n { } // error: insufficient reads
  }
  0
}

function Call(c: Cell): int {
  assert true by {
    for i := 0 to c.Data() { } // error: insufficient reads
  }
  0
}

class WithConstant {
  var data: nat
  const k: int := assert true by { for i := 0 to data { } } 0 // error: insufficient reads
}

// The same reads in other statements of a proof have always been checked
function Assignment(c: Cell): int {
  assert true by {
    var x := c.data; // error: insufficient reads
  }
  0
}

function If(c: Cell): int {
  assert true by {
    if c.data == 0 { } // error: insufficient reads
  }
  0
}

// Controls

function WithReads(c: Cell, n: nat): int
  reads c
{
  assert true by {
    for i := 0 to c.data { }
    for i := 0 * c.data to 5 { }
    for i := n + c.data downto n { }
    for i := 0 to c.Data() { }
  }
  0
}

function NoHeap(c: Cell, n: nat): int {
  assert true by {
    for i := 0 to n { }
    for i := 0 to c.size { }
  }
  0
}

lemma InLemma(c: Cell) {
  for i := 0 to c.data { }
}

method InMethod(c: Cell) {
  for i := 0 to c.data { }
}

function ByMethod(c: Cell): (r: int)
  reads c
{
  c.data
} by method {
  r := 0;
  for i := 0 to c.data
    invariant r == i
  {
    r := r + 1;
  }
}
