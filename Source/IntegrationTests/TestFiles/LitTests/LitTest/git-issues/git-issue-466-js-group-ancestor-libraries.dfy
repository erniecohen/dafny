// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-group-ancestor-libraries.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "ForeignParent", "./ForeignParent.js"} ParentA {
  import ParentB
  function Count(n: nat): nat { if n == 0 then 0 else 1 + ParentB.Count(n-1) }
  trait {:extern "NativeRoot"} Root extends object {
    function Twice(): int { 26 }
    function Seed(): nat { ParentB.Count(3) }
    const Token: int := 13
  }
  trait {:extern "NativeGeneric"} Generic<T> extends object {
    function Echo(value: T): T { value }
  }
}
module ParentB {
  import ParentA
  function Count(n: nat): nat { if n == 0 then 0 else 1 + ParentA.Count(n-1) }
}
module {:extern "ForeignParentRefined", "./ForeignParentRefined.js"} ParentRefined refines ParentA { }
// CONSUMER
module {:extern "ForeignChild", "./ForeignChild.js"} ChildA {
  import ChildB
  import ParentA
  trait {:extern "NativeView"} View extends ParentA.Root {
    function Value(): int { Twice() + Token + 2 }
  }
  class {:extern "NativeViewer"} Viewer extends View, ParentA.Generic<int> {
    static method {:extern} Make() returns (value: Viewer) ensures fresh(value)
  }
  class Mirror extends View, ParentA.Generic<int> { constructor () { } }
  method {:extern "Owner.Tools", "Check"} Check() returns (ok: bool) ensures ok
  function Count(n: nat): nat { if n == 0 then 0 else 1 + ChildB.Count(n-1) }
}
module ChildB {
  import ChildA
  function Count(n: nat): nat { if n == 0 then 0 else 1 + ChildA.Count(n-1) }
}
module {:extern "ForeignRefined", "./ForeignRefined.js"} Refined refines ChildA { }
// CLIENT
module Checks {
  import ParentA import ChildA import Refined
  method {:main} Main() {
    var native := ChildA.Viewer.Make();
    var refined := Refined.Viewer.Make();
    var generated := new ChildA.Mirror();
    var later := new Refined.Mirror();
    assert native.Twice() == 26 && native.Token == 13 && native.Value() == 41;
    assert refined.Echo(7) == 7 && later.Echo(11) == 11;
    print native.Value(), " ", refined.Value(), " ", generated.Value(), " ", later.Value(), "\n";
    print native.Seed(), " ", ParentA.Count(7), " ", ChildA.Count(9), "\n";
    print native.Echo(17), " ", later.Echo(19), "\n";
    var obj: object := native;
    var gen: object := generated;
    print obj is ParentA.Root, " ", obj is ChildA.View, " ", obj is Refined.View, "\n";
    print gen is ParentA.Root, " ", gen is ChildA.View, "\n";
    var ok := ChildA.Check();
    assert ok;
    print ok, "\n";
  }
}
