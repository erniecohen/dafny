// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-mutable-defaults.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%S/Inputs" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "defaults"} A {
  import B
  trait Storage extends object { var Inherited: array<int> }
  class {:extern} Cell extends Storage {
    var Items: array<int>
    var Other: array<int>
    var Matrix: array2<int>
    var Cube: array3<int>
    var Alias: B.Fresh
    var Written: array<int>
    const Fixed: array<int>
    var {:extern} SawDefaults: bool
    constructor {:extern} (recurse: bool)
      ensures SawDefaults && Items.Length == 0 && Matrix.Length0 == 0 && Matrix.Length1 == 0
      ensures Written.Length == 1 && Written[0] == 17 && Fixed.Length == 0
    constructor {:extern} Empty()
      ensures SawDefaults && Written.Length == 1 && Written[0] == 17
    constructor Explicit()
      ensures Written.Length == 1 && Written[0] == 23
    { Written := new int[1](i => 23); }
  }
  class {:extern} Generic<T(0)> {
    var Data: array<T>
    constructor {:extern} () ensures Data.Length == 0
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n - 1) }
}
module B {
  import A
  type Fresh = array<int>
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}
module {:extern "RefinedFresh"} Refined refines A { }
// CLIENT
module Client {
  import A
  import Refined
  method {:main} Main() {
    var first := new A.Cell(true);
    var second := new A.Cell(false);
    assert first.SawDefaults && second.SawDefaults;
    assert first.Items.Length == 0 && second.Items.Length == 0;
    assert first.Written[0] == 17 && second.Written[0] == 17;
    print first.SawDefaults, " ", second.SawDefaults, " ", first.Items.Length, " ", first.Written[0], "\n";
    var refined := new Refined.Cell(true);
    assert refined.SawDefaults;
    print refined.SawDefaults, " ", refined.Matrix.Length0, " ", refined.Matrix.Length1, "\n";
    var explicit := new A.Cell.Explicit();
    assert explicit.Written[0] == 23;
    print explicit.Written[0], "\n";
    var generic := new A.Generic<int>();
    var refinedGeneric := new Refined.Generic<bool>();
    print generic.Data.Length, " ", refinedGeneric.Data.Length, "\n";
  }
}
