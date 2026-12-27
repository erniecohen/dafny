// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unchecked-declared-witnesses "%s" >> "%t"
// RUN: %exits-with 0 %run --legacy-unchecked-declared-witnesses "%S/Inputs/github-issue-820-run.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-820-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/820): that a subset type is declared to be
// auto-initializable, (0), or nonempty, (00), was compared with its base type, but not with its witness clause.
// A client that imports the type opaquely has only the declaration, and proved false from it.

module Types {
  export provides Empty, Absurd

  type Empty(00) = x: int | false witness * // error
  lemma Absurd(e: Empty) ensures false { }

  type AutoInitOptOut(0) = x: int | x > 5 witness * // error
  type AutoInitGhost(0) = x: int | x > 5 ghost witness 6 // error
  type WithEquality(==,0) = x: int | x > 5 witness * // error
  type Generic(00)<X> = s: seq<X> | |s| > 0 witness * // error
}

module Client {
  import Types

  ghost function Arbitrary<X(00)>(): X { var x: X :| true; x }
  lemma False()
    ensures false
  {
    Types.Absurd(Arbitrary<Types.Empty>());
  }
}

method Control() {
  assert false;
}
