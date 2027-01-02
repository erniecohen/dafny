// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// A for-loop that may be infinite is not ghost, even if its body is: if the compiler erased it, the code after it, which
// the verifier takes to be unreachable, would be run.  Here, a tail call may be followed only by ghost code.

method {:tailrecursion} InfiniteUp(n: nat) decreases * {
  if n != 0 {
    InfiniteUp(n - 1); // error: followed by a loop that is not ghost
    for i := 0 to * { }
  }
}

method {:tailrecursion} InfiniteDown(n: nat) decreases * {
  if n != 0 {
    InfiniteDown(n - 1); // error: followed by a loop that is not ghost
    for i := 0 downto * { ghost var x := i; }
  }
}

method {:tailrecursion} Declared(n: nat) decreases * {
  if n != 0 {
    Declared(n - 1); // error: followed by a loop that is not ghost
    for i := 0 to * decreases * { }
  }
}

method {:tailrecursion} Finite(n: nat) decreases * {
  if n != 0 {
    Finite(n - 1); // fine, the loops that follow are ghost
    for i := 0 to 10 { }
    for i := 0 to * invariant i <= 10 decreases 10 - i { ghost var x := i; assume {:axiom} i < 10; }
  }
}
