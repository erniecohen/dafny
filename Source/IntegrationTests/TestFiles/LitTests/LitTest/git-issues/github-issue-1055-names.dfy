// RUN: %run "%s" > "%t"
// RUN: %run --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-1055-names-false.dfy" >> "%t"
// RUN: %verify --legacy-ghost-refined-constant "%S/Inputs/github-issue-1055-names-false.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1055): the names in the value of a "ghost const" that refines a
// constant referred to the declarations of the refined module, not to those of the refining module. "First" crashed the
// verifier, and the datatype value in "Second" was refused.

abstract module Abstract {
  function F(): int
  const x: int := F()
  lemma Same() ensures x == F() { }
}
module First refines Abstract {
  function F(): int { 5 }
  ghost const x: int
  lemma Five() ensures x == 5 { }
}
module AlsoFirst refines Abstract {
  function F(): int { 6 }
  ghost const x: int
  lemma Six() ensures x == 6 { }
}

module Base {
  datatype D = D(n: int)
  function G(): int { 7 }
  const d: D := D(G())
  class Class {
    static const s: int := G() + 1
    constructor() { }
  }
}
module Second refines Base {
  ghost const d: D
  class Class ... { static ghost const s: int }
  lemma Values() ensures d == D(7) && Class.s == 8 { }
}

method Main() {
  print Base.d, " ", Base.Class.s, " ", First.F(), " ", AlsoFirst.F(), "\n";
}

// The variables of a ghost constant are ghost, so it is enough that X has a value, which need not be known to the compiler
class Nonempty<X(00)> {
  ghost const Instance: X := var x: X :| true; x
  static ghost const Static: X := var x: X :| true; x
}
