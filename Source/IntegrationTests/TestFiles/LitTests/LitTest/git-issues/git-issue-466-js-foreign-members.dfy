// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-foreign-members.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "ForeignOutside", "./ForeignOutside.js"} Outside {
  method {:extern} NativeObject(value: int) returns (result: object)
  trait {:extern "Qualified.Owner", "OuterMarker"} OuterMarker extends object {
    function OutsideOne(): int { 1 }
  }
  trait {:extern "NativeRoot"} Root extends OuterMarker {
    function Twice(): int { 26 }
    const Token: int := 13
  }
}
module A {
  import B
  datatype Wrapped = Wrap(value: int)
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n-1) }
}
module {:extern "ForeignB", "./ForeignB.js"} B {
  import A
  import Outside
  trait {:extern "Qualified.Owner", "Marker"} Marker extends object {
    function One(): int { 1 }
  }
  trait Generated extends object {
    function Three(): int { 3 }
  }
  trait Left extends Outside.Root { }
  trait Right extends Outside.Root { }
  trait {:extern "NativeView"} View extends Left, Right, Generated {
    function {:extern} Read(): int reads this
    method Next(n: int) returns (r: int) ensures r == n + 1 { r := n + 1; }
    function {:extern} Value(): int reads this { Read() + Twice() + Three() + A.Count(2) }
    static function Tag(): int { 17 }
    static const GeneratedMark: int := 5
    const Stamp: int := 19
  }
  trait {:extern "NativeGeneric"} Generic<T> extends object {
    function Echo(value: T): T { value }
  }
  class {:extern "NativeViewer"} Viewer extends View, Generic<int>, Marker {
    static method {:extern} Make(value: int) returns (result: Viewer)
      ensures fresh(result) && result.Read() == value
  }
  class GenericMirror<T> extends Generic<T> { constructor () { } }
  class Mirror extends View, Generic<int>, Marker {
    var Stored: int
    constructor(value: int) ensures Stored == value { Stored := value; }
    function Read(): int reads this { Stored }
  }
  class {:extern "Qualified.Owner", "Box"} Box {
    var {:extern "Ignored.Owner", "number"} Number: int
    constructor {:extern} (value: int) ensures Number == value
    method {:extern "Ignored.Owner", "Put"} Set(value: int)
      modifies this
      ensures Number == value
    function {:extern} Read(): int reads this
    static method {:extern} Make(value: int) returns (result: Box)
      ensures fresh(result) && result.Number == value
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n-1) }
}
module {:extern "ForeignRefined", "./ForeignRefined.js"} Refined refines B { }
abstract module Abstract refines B { }
module {:extern "ForeignFinal", "./ForeignFinal.js"} Final refines Abstract { }
module Checks {
  import A
  import Outside
  import B
  import Refined
  import Final
  method {:main} Main() {
    var native := B.Viewer.Make(7);
    var refined := Refined.Viewer.Make(11);
    var final := Final.Viewer.Make(13);
    assert native.Read() == 7 && refined.Read() == 11 && final.Read() == 13;
    var mirror := new B.Mirror(23);
    var later := new Final.Mirror(29);
    var next := native.Next(73);
    var generatedNext := later.Next(79);
    assert next == 74 && generatedNext == 80;
    print next, " ", generatedNext, "\n";
    print native.Value(), " ", refined.Value(), " ", final.Value(), "\n";
    print mirror.Value(), " ", later.Value(), "\n";
    var generic := new Final.GenericMirror<A.Wrapped>();
    assert generic.Echo(A.Wrap(71)).value == 71;
    print generic.Echo(A.Wrap(71)).value, "\n";
    print native.Echo(31), " ", final.Echo(37), " ", later.Echo(41), "\n";
    print native.One(), " ", later.One(), " ", native.OutsideOne(), " ", later.OutsideOne(), "\n";
    print native.Token, " ", final.Stamp, " ", B.View.Tag(), " ", B.View.GeneratedMark, "\n";
    var asObject: object := native;
    print asObject is B.View, " ", asObject is Outside.Root, " ", asObject is B.Generated, " ", asObject is Final.View, "\n";
    var box := new B.Box(43);
    var other := B.Box.Make(47);
    var refinedBox := Refined.Box.Make(67);
    print refinedBox.Read(), "\n";
    assert box.Number == 43 && other.Number == 47;
    box.Set(53);
    other.Number := 59;
    assert box.Number == 53 && other.Number == 59;
    print box.Read(), " ", other.Read(), "\n";
    var objectBox: object := box;
    print objectBox is B.Box, "\n";
    var chosen := if box.Number == 53 then box else other;
    chosen.Set(61);
    print box.Number, " ", other.Number, "\n";
  }
}
