// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-native-subnamespaces.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "ForeignA", "./ForeignA.js"} A {
  import B
  datatype Wrapped = Wrap(value: int)
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n - 1) }
  class {:extern "ForeignA.Nested.Native", "RawBox"} ImportedBox {
    constructor {:extern} (ghost erased: int, value: int)
  }
}
module {:extern "ForeignB", "./ForeignB.js"} B {
  import A
  import Native = A
  class {:extern "ForeignB.Native", "Box"} Box {
    var {:extern "number"} Number: int
    constructor {:extern} (ghost erased: int, value: int) ensures Number == value
    method {:extern} Put(value: int) modifies this ensures Number == value
    static method {:extern} Make(value: int) returns (result: Box)
      ensures fresh(result) && result.Number == value
    function Twice(): int reads this { Number + Number }
    static function Tag(): int { 17 }
  }
  class {:extern "ForeignA.Nested.Native", "Cell"} Cell<T(0)> {
    var Stored: T
    constructor(value: T) ensures Stored == value { Stored := value; }
    function Read(): T reads this { Stored }
  }
  method {:extern} Check() returns (result: bool) ensures result
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}
module {:extern "ForeignRefined", "./ForeignRefined.js"} Refined refines B { }
abstract module Abstract refines B { }
module {:extern "ForeignFinal", "./ForeignFinal.js"} Final refines Abstract { }
// CLIENT
module Checks {
  import A
  import B
  import Refined
  import Final
  method {:main} Main() {
    var box := new B.Box(99, 7);
    var refined := Refined.Box.Make(11);
    var final := new Final.Box(101, 13);
    assert box.Twice() == 14 && refined.Twice() == 22 && final.Twice() == 26;
    print box.Twice(), " ", refined.Twice(), " ", final.Twice(), "\n";
    box.Put(19);
    assert box.Twice() == 38;
    print box.Twice(), " ", B.Box.Tag(), " ", Final.Box.Tag(), "\n";
    var cell := new B.Cell<A.Wrapped>(A.Wrap(23));
    var later := new Final.Cell<int>(29);
    assert cell.Read().value == 23 && later.Read() == 29;
    print cell.Read().value, " ", later.Read(), "\n";
    var asObject: object := box;
    print asObject is B.Box, " ", asObject is Final.Box, " ", asObject is A.ImportedBox, "\n";
    var imported := new A.ImportedBox(103, 31);
    var importedObject: object := imported;
    print importedObject is A.ImportedBox, " ", importedObject is B.Box, "\n";
    var valid := B.Check();
    assert valid;
    print valid, "\n";
  }
}
