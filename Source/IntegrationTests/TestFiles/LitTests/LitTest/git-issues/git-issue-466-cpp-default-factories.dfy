// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp-default-factories.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Factories {
  import Forward
  type Positive = x: int | 0 < x witness 17
  type Negative = x: int | x < 0 witness -11
  newtype {:nativeType "ushort"} NativePositive = x: int | 0 < x < 65536 witness 31
  newtype {:nativeType "byte"} Native<T(0)> = x: int | 0 < x < 256 witness Forward.Seed<T>()
  newtype {:nativeType "long"} Signed<T(0),U(0)> = x: int | -9223372036854775808 <= x < 0 witness Forward.SignedSeed<T,U>()
  datatype Box<T> = Box(value: T)
  datatype Auto<T(0)> = Auto(value: T)
  datatype Pair<T,U> = Pair(first: T, second: U)
  class Cell<T(0)> {
    var value: T
    constructor() {}
    method Reset() modifies this { var a := new T[2]; value := a[1]; }
    function Read(): T reads this { value }
  }
  class Maker<T(0)> {
    constructor() {}
    static const Code: int := Forward.Seed<T>()
    function Echo<U(0)>(value: U): U { Forward.Echo<U>(value) }
    method Make() returns (c: Cell<Box<T>>) ensures fresh(c) { c := new Cell<Box<T>>(); }
    method PairWith<U(0)>() returns (c: Cell<Pair<T,U>>) ensures fresh(c) {
      c := new Cell<Pair<T,U>>();
    }
  }
  method EmptyArrayCell() returns (c: Cell<array<Positive>>) ensures fresh(c) {
    c := new Cell<array<Positive>>();
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + Forward.Count(n-1) }
}
module Forward {
  import Factories
  function Seed<T(0)>(): int { 7 }
  function SignedSeed<T(0),U(0)>(): int { -9 }
  function Echo<T(0)>(value: T): T { value }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + Factories.Count(n-1) }
  method Fresh<T(0)>() returns (c: Factories.Cell<Factories.Box<T>>) ensures fresh(c) {
    var m := new Factories.Maker<T>(); c := m.Make();
  }
}
module RefinedFactories refines Factories {}
// CLIENT
module FactoryChecks {
  import Factories import Forward import RefinedFactories
  method Storage() {
    var positive := new Factories.Cell<Factories.Positive>();
    var negative := new Factories.Cell<Factories.Negative>();
    var native := new Factories.Cell<Factories.NativePositive>();
    assert positive.value > 0 && negative.value < 0 && native.value >= 1;
    expect positive.Read() == 17 && negative.Read() == -11 && native.Read() == 31;
    positive.Reset(); negative.Reset(); native.Reset();
    expect positive.Read() == 17 && negative.Read() == -11 && native.Read() == 31;
    expect Forward.Echo<Factories.Positive>(positive.value) == 17;
    var arrays := Factories.EmptyArrayCell();
    var nullable: array?<Factories.Positive> := arrays.value;
    expect !(nullable == null);
    var tuple := new Factories.Cell<(Factories.Positive,bool)>();
    expect tuple.value.0 == 17 && !tuple.value.1;
    var sequence := new Factories.Cell<seq<Factories.Positive>>();
    var valuesSet := new Factories.Cell<set<Factories.Positive>>();
    var valuesMap := new Factories.Cell<map<bool,Factories.Positive>>();
    expect sequence.value == [] && valuesSet.value == {} && valuesMap.value == map[];
    print positive.Read(), " ", negative.Read(), " ", native.Read() == 31, "\n";
  }
  method Escaping() {
    var boxed := Forward.Fresh<Factories.Positive>();
    boxed.Reset(); expect boxed.value.value == 17;
    var maker := new Factories.Maker<Factories.Positive>();
    var pair := maker.PairWith<bool>();
    pair.Reset(); expect pair.value.first == 17 && pair.value.second == false;
    var ds := new Factories.Box<Factories.Positive>[1]; expect ds[0].value == 17;
    var auto := new Factories.Auto<Factories.Positive>[1]; expect auto[0].value == 17;
    expect maker.Echo<bool>(true);
    expect Factories.Maker<Factories.Positive>.Code == 7;
    print boxed.value.value, " ", pair.value.first, " ", pair.value.second, " ", ds[0].value, "\n";
  }
  method Witnesses() {
    var ns := new Factories.Native<Factories.Positive>[1]; expect ns[0] == 7;
    var signed := new Factories.Signed<Factories.Positive,bool>[1]; expect signed[0] == -9;
    var cell := new Factories.Cell<Factories.Native<Factories.Positive>>();
    expect cell.value == 7;
    var refined := new RefinedFactories.Cell<Factories.Positive>(); expect refined.value == 17;
    var refinedNative := new RefinedFactories.Native<Factories.Positive>[1]; expect refinedNative[0] == 7;
    print ns[0] == 7, " ", signed[0] == -9, " ", cell.value == 7, " ", refined.value, " ", Factories.Count(5), "\n";
  }
  method Main() { Storage(); Escaping(); Witnesses(); }
}
