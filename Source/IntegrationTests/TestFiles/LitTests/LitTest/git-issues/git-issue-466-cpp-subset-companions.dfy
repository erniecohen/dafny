// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --relax-definite-assignment "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp-subset-companions.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Subsets {
  import Later
  datatype OwnBox<T> = OwnBox
  type Positive = x: int | x > 0 witness 17
  type Limited<T(0)> = x: int | x > 0 witness Later.Seed<T>()
  type Empty<T(0)> = xs: seq<T> | |xs| == 0 witness Later.Empty<T>()
  type Reordered<A(0), B(0)> = xs: seq<B> | |xs| == 0 witness Later.Empty<B>()
  type Boxed<T(0)> = x: Later.Box<T> | true witness Later.Box
  type Plain<T> = xs: seq<T> | |xs| == 0 witness []
  type Nested<T(0)> = x: Limited<T> | x > 0 witness Later.Seed<T>()
  class Cell<T(0)> {
    var value: T
    constructor() {}
    method Reset() modifies this { var a := new T[1]; value := a[0]; }
  }
  method Defaults<T(0)>() returns (a: array<Limited<T>>) ensures fresh(a) && a.Length == 1 { a := new Limited<T>[1]; }
}
module Later {
  import Subsets
  datatype Box<T> = Box
  type OtherBoxed<T(0)> = x: Subsets.OwnBox<T> | true witness Subsets.OwnBox
  function Seed<T(0)>(): int { 7 }
  function Empty<T(0)>(): seq<T> { [] }
  function Even(n: nat): bool { n == 0 || Odd(n-1) }
  function Odd(n: nat): bool { n != 0 && Even(n-1) }
}
module Refined refines Subsets {}
// CLIENT
module Checks {
  import Subsets import Later import Refined
  method Main() {
    var first := new Subsets.Cell<Subsets.Limited<bool>>();
    var second := new Subsets.Cell<Subsets.Empty<Subsets.Positive>>();
    var third := new Subsets.Cell<Subsets.Reordered<Subsets.Positive,bool>>();
    var boxed := new Subsets.Cell<Subsets.Boxed<Subsets.Positive>>();
    expect boxed.value.Box?;
    var other := new Subsets.Cell<Later.OtherBoxed<Subsets.Positive>>();
    expect other.value.OwnBox?;
    var plain := new Subsets.Cell<Subsets.Plain<bool>>();
    var nested := new Subsets.Cell<Subsets.Nested<Subsets.Positive>>();
    assert first.value > 0 && |second.value| == 0;
    expect first.value == 7 && second.value == [] && third.value == [] && plain.value == [];
    first.Reset(); second.Reset(); nested.Reset();
    var a := Subsets.Defaults<Subsets.Positive>();
    var refined := new Subsets.Cell<Refined.Limited<bool>>();
    expect a[0] == 7 && nested.value == 7 && refined.value == 7;
    expect Later.Even(8) && !Later.Odd(8);
    print first.value, " ", |second.value|, " ", |third.value|, " ", |plain.value|, " ", nested.value, " ", a[0], " ", refined.value, "\n";
  }
}
