// RUN: %verify --cores 2 --general-newtypes --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-prototype-defaults.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%S/Inputs" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "NativeDefaults"} A {
  import B
  trait Storage extends object { var Inherited: bool }
  class {:extern} Cell extends Storage {
    const Fixed: bool
    var ReadDefault: bool
    var Written: bool
    var Number: int
    var Items: seq<int>
    var Members: set<int>
    var Mapping: map<int, int>
    var Token: B.Token
    var Factory: () -> array<int>
    var Small: B.Small
    var Fraction: real
    var Bits: bv8
    var Character: char
    var Nested: B.Box<B.Box<int>>
    var Chain: B.CheckedChain
    var Witness: B.Positive
    var Array: array?<int>
    var Reference: object?
    var {:extern} SawDefaults: bool
    constructor {:extern} (value: bool)
      ensures SawDefaults && Written == value && Inherited == value && Fixed == value
    constructor {:extern} Default()
      ensures SawDefaults && Written && Inherited && Fixed
    constructor Explicit(value: bool)
      ensures Written == value && Fixed == value
    { Written := value; Fixed := value; }
    function Read(): bool reads this { Written }
    function InheritedRead(): bool reads this { Inherited }
  }
  class {:extern} Generic<T(0)> {
    var Flag: bool
    var Empty: seq<T>
    var Phantom: B.Phantom<seq<T>>
    var Number: B.PhantomNumber<T>
    var Factory: () -> seq<T>
    constructor {:extern} () ensures !Flag && Empty == []
    function Read(): bool reads this { Flag }
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n - 1) }
}
module B {
  import A
  datatype Token = Token(flag: bool)
  datatype Phantom<X(0)> = Phantom
  newtype PhantomNumber<X(0)> = int
  newtype Small = x: int | 0 <= x < 256 witness 9
  datatype Box<T(0)> = Box(value: T)
  datatype Chain = End | Next(tail: Chain)
  type CheckedChain = x: Chain | true witness Next(End)
  type Positive = x: int | 0 < x witness 7
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}
module {:extern "RefinedDefaults"} Refined refines A { }
// CLIENT
module Client {
  import A
  import Refined
  method {:main} Main() {
    var first := new A.Cell(true);
    var second := new A.Cell(false);
    assert first.SawDefaults && second.SawDefaults;
    assert first.Read() && !second.Read();
    assert first.Fixed && !second.Fixed;
    assert first.InheritedRead() && !second.InheritedRead();
    print first.Nested.value.value, " ";
    print first.SawDefaults, " ", first.Read(), " ", second.Read(), " ", first.InheritedRead(), "\n";
    var explicit := new A.Cell.Explicit(false);
    assert !explicit.Read();
    print explicit.Read(), " ", explicit.Fixed, "\n";
    var refined := new Refined.Cell(true);
    assert refined.SawDefaults && refined.Read() && refined.InheritedRead();
    print refined.SawDefaults, " ", refined.Read(), " ", refined.InheritedRead(), "\n";
    var generic := new A.Generic<int>();
    var refinedGeneric := new Refined.Generic<bool>();
    assert !generic.Read() && !refinedGeneric.Read();
    print generic.Read(), " ", refinedGeneric.Read(), "\n";
  }
}
