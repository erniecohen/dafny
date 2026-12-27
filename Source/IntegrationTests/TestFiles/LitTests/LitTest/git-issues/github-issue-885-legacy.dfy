// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --legacy-statement-substitution

// The option restores the old substitution, which drops the clauses of opaque blocks and "for" loops (issue 885).

method OpaqueBlock() {
  var g := () => (assert true by { opaque ensures 0 == 1 { } } 0);
}

method ForLoop(n: nat) {
  var g := (x: int) => (assert true by { for i := 0 to n { assert i != x; } } 0);
}

method LoopWithoutBody() {
  var g := (x: int) => (assert true by {
    ghost var j := 0;
    while j < x invariant j <= 10
    assert j == 0;
  } 0);
}
