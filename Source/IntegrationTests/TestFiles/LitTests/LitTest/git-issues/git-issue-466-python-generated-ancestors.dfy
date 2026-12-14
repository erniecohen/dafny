// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-python-generated-ancestors.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "Foreign"} Native {
  import APeer
  import BReady
  trait Marker extends object {}
  function Snapshot(): int { BReady.Seed() }
  function Audit(): bool { true }
}
module APeer {
  import Native
  import BReady
  class ABlocked extends Native.Marker {
    constructor () {}
    function Value(): int { Native.Snapshot() }
  }
}
module Root {
  import BReady
  trait ZRoot<T> extends object {
    function RootValue(): int { 40 }
  }
}
module Middle {
  import Root
  import Native
  import BReady
  trait ZNative extends Native.Marker {}
  trait ZLeft<T> extends Root.ZRoot<T> {
    function Left(): int { 1 }
  }
  trait ZRight<T> extends Root.ZRoot<T> {
    function Right(): int { 1 }
  }
}
module BReady {
  import APeer
  import Middle
  function Seed(): int { 42 }
  class ZReady extends Middle.ZLeft<int>, Middle.ZRight<int> {
    constructor () {}
    function Value(): int { RootValue() + Left() + Right() }
  }
  class ZLate extends Middle.ZLeft<int>, Middle.ZNative {
    constructor () {}
    function Value(): int { Seed() }
  }
  class Generic<T(0)> extends Middle.ZLeft<T>, Middle.ZRight<T> {
    var Item: T
    constructor (value: T) ensures Item == value { Item := value; }
    function Value(): int { RootValue() + Left() + Right() }
  }
}
method Main() {
  var x := new APeer.ABlocked();
  var y := new BReady.ZReady();
  var late := new BReady.ZLate();
  assert late.Value() == 42;
  var generic := new BReady.Generic<int>(9);
  assert generic.Value() == 42 && generic.Item == 9;
  assert x.Value() == 42 && y.Value() == 42;
  print x.Value(), " ", y.Value(), " ", late.Value(), " ", generic.Item, " ", generic.Value(), " ", Native.Audit(), "\n";
}
