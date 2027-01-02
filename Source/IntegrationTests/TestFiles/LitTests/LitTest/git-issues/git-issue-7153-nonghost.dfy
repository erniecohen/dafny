// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// In a compiled method or an iterator, such a statement is reported only once.

method NonGhostMethod()
  ensures (assert false by { return; } true) // error
{
}

iterator Iter() yields (x: int) {
  ghost var y := (assert true by { yield; } 0); // error
}
