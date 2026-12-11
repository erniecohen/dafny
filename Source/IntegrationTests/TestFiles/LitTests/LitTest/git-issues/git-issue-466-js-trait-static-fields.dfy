// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-trait-static-fields.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module TraitA {
  import TraitB
  datatype Wrapped = Wrap(value: int)
  trait {:extern "Native.Types", "Local"} Local {
    static const {:extern "Native.Values", "first"} First: int
    static const {:extern "Other.Values", "first"} Other: int
    static function Read(): int { First }
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + TraitB.Count(n-1) }
}
module TraitB {
  import TraitA
  trait {:extern "Native.Types", "Foreign"} Foreign {
    static const {:extern "Native.Values", "second"} Second: int
    static function Read(): int { Second }
  }
  trait {:extern "Native.Types", "Generic"} Generic<T(0)> {
    static const {:extern "Native.Generic", "zero"} Zero: T
    static function Read(): T { Zero }
  }
  method {:extern "Native.Tools", "Check"} Check() returns (ok: bool) ensures ok
  function Count(n: nat): nat { if n == 0 then 0 else 1 + TraitA.Count(n-1) }
}
module TraitRefined refines TraitB { }
abstract module TraitAbstract refines TraitB { }
module TraitFinal refines TraitAbstract { }
// CLIENT
module Checks {
  import TraitA import TraitB import TraitRefined import TraitFinal
  method {:main} Main() {
    assert TraitA.Local.Read() == TraitA.Local.First;
    assert TraitB.Foreign.Read() == TraitB.Foreign.Second;
    assert TraitRefined.Foreign.Read() == TraitRefined.Foreign.Second;
    assert TraitFinal.Foreign.Read() == TraitFinal.Foreign.Second;
    print TraitA.Local.First, " ", TraitA.Local.Other, " ", TraitB.Foreign.Second, "\n";
    print TraitRefined.Foreign.Read(), " ", TraitFinal.Foreign.Read(), "\n";
    print TraitB.Generic<int>.Read(), " ", TraitFinal.Generic<bool>.Zero, "\n";
    var wrapped := TraitFinal.Generic<TraitA.Wrapped>.Read();
    print wrapped.value, " ", TraitA.Count(9), "\n";
    var ok := TraitB.Check();
    assert ok;
    print ok, "\n";
  }
}
