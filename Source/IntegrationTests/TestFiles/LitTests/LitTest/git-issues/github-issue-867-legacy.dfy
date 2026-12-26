// RUN: %verify --legacy-method-reads-checks "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The old rule, which --legacy-method-reads-checks restores, does not check the reads of the bounds of a "for" loop.

class Cell { var data: nat }

function F(c: Cell): int {
  assert true by {
    for i := 0 to c.data { }
  }
  0
}
