// RUN: %verify --cores 1 "%s" > "%t"
// RUN: %verify --cores 1 --disable-nonlinear-arithmetic "%S/Inputs/github-issue-1067-nonlinear-arithmetic-option.dfy" >> "%t"
// RUN: %exits-with 4 %verify --cores 1 "%S/Inputs/github-issue-1067-nonlinear-arithmetic-disabled.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// One solver process verifies the lemmas of both modules. A module that disables nonlinear arithmetic must not
// disable it for the lemmas that the process verifies later.

@DisableNonlinearArithmetic
module A {
  lemma Trivial(x: int)
    ensures x + 0 == x
  {
  }
}

module B {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y
  {
  }
}
