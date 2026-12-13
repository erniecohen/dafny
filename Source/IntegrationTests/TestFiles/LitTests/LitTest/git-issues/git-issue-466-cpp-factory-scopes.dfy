// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --general-traits=legacy --relax-definite-assignment --recursive-modules "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp-factory-scopes.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Scopes {
  type Positive = n: int | n > 0 witness 17
  datatype D<T(0)> = D(x: T) {
    method Default() returns (r: T) {}
    // FLAGGED-MEMBERS-BEGIN
    method ArrayDefault() returns (r: T) { var a := new T[1]; r := a[0]; }
    method Again() returns (r: T) { r := Default(); }
    function Read(): T { x }
    function ReadAgain(): T { Read() }
    // FLAGGED-MEMBERS-END
  }
  trait Marker {}
  class Carrier<T(0)> extends Marker {
    var value: T
    constructor() {}
    method Default() returns (r: T) {}
    function Read(): T reads this { value }
    // FLAGGED-MEMBERS-BEGIN
    method ArrayDefault() returns (r: T) { var a := new T[1]; r := a[0]; }
    method Generic<U(0)>() returns (r: U) { var a := new U[1]; r := a[0]; }
    // FLAGGED-MEMBERS-END
  }
}
// CLIENT
module ScopeChecks {
  import Scopes
  method Main() {
    var integer: Scopes.D<int> := Scopes.D(9);
    var first := integer.Default();
    var second := integer.ArrayDefault();
    var third := integer.Again();
    expect first == 0 && second == 0 && third == 0;
    expect integer.Read() == 9 && integer.ReadAgain() == 9;
    var positive: Scopes.D<Scopes.Positive> := Scopes.D(19);
    var p := positive.Default();
    var q := positive.ArrayDefault();
    var r := positive.Again();
    assert p > 0 && q > 0 && r > 0;
    expect p == 17 && q == 17 && r == 17;
    expect positive.Read() == 19 && positive.ReadAgain() == 19;
    var boolean: Scopes.D<bool> := Scopes.D(true);
    var b := boolean.ArrayDefault(); expect !b;
    var ints := new Scopes.Carrier<int>();
    var i := ints.Default(); var j := ints.ArrayDefault();
    expect ints.Read() == 0 && i == 0 && j == 0;
    var bools := new Scopes.Carrier<bool>();
    var k := bools.Default(); expect bools.Read() == k;
    var sequences := new Scopes.Carrier<seq<Scopes.Positive>>();
    var sequence := sequences.Default(); expect sequence == [];
    var generic := ints.Generic<Scopes.Positive>(); expect generic == 17;
    print first, " ", p, " ", b, " ", i, " ", bools.Read() == k, " ", generic, "\n";
  }
}
