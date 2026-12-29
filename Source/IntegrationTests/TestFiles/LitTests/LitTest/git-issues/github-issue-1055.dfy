// RUN: %run "%s" > "%t"
// RUN: %run --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 2 %verify "%S/Inputs/github-issue-1055-rejected.dfy" >> "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%S/Inputs/github-issue-1055-rejected.dfy" >> "%t"
// RUN: %run --legacy-unchecked-const-proofs "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1055): a "ghost const" that refines a constant shares its value
// with that constant. The check of the value turned the variables in it into ghosts, so the C# code of the refined
// constant used variables that it did not declare.

module Base {
  const Let: int := var y := 3; y + 1
  const Pattern: int := var (a, b) := (2, 3); a + b
  const SuchThat: int := var y :| y == 6; y
  const Lambda: int -> int := x => var y := x + 1; y
  const Match: int := match (7, 0) case (a, b) => var c := a; c + b
  const Proof: int := var y := 8; assert y == 8 by { var z := y; assert z == 8; } y
  class Class {
    const Instance: int := var y := 9; y
    static const Static: int := var y := 10; y
    constructor() { }
  }
  trait Trait { const Inherited: int := var y := 11; y }
  class Child extends Trait { constructor() { } }
  datatype Datatype = Datatype { const Member: int := var y := 12; y }
}

module Refinement refines Base {
  ghost const Let: int
  ghost const Pattern: int
  ghost const SuchThat: int
  ghost const Lambda: int -> int
  ghost const Match: int
  ghost const Proof: int
  class Class ... {
    ghost const Instance: int
    static ghost const Static: int
  }
  trait Trait ... { ghost const Inherited: int }
  datatype Datatype ... { ghost const Member: int }
}

module SecondRefinement refines Refinement { }

method Main() {
  print Base.Let, " ", Base.Pattern, " ", Base.SuchThat, " ", Base.Lambda(6), " ", Base.Match, " ", Base.Proof, "\n";
  var c := new Base.Class();
  var t := new Base.Child();
  print c.Instance, " ", Base.Class.Static, " ", t.Inherited, " ", Base.Datatype.Datatype.Member, "\n";
}
