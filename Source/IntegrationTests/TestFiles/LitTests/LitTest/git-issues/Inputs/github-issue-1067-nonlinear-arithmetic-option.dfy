// The command line disables nonlinear arithmetic, and module B enables it again.

module A {
  lemma Trivial(x: int)
    ensures x + 0 == x
  {
  }
}

module {:disableNonlinearArithmetic false} B {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y
  {
  }
}
