// The modules that disable nonlinear arithmetic still do so, before and after a module that uses it.

@DisableNonlinearArithmetic
module A {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y // error: needs nonlinear arithmetic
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

@DisableNonlinearArithmetic
module C {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y // error: needs nonlinear arithmetic
  {
  }
}
