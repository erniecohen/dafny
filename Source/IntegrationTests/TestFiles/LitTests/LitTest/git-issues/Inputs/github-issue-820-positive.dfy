// Used by github-issue-820.dfy: declarations that agree with the witness clauses, which the verifier checks
// (https://github.com/erniecohen/dafny/issues/820).
module Types {
  export provides Compiled, CompiledNonempty, Ghost, Zero, ZeroNonempty, OptOut, Reference, Synonym, Constant

  type Compiled(0) = x: int | x > 5 witness 6
  type CompiledNonempty(00) = x: int | x > 5 witness 6
  type Ghost(00) = x: int | x > 5 ghost witness 6
  type Zero(0) = x: int | x < 5
  type ZeroNonempty(00) = x: int | x < 5
  type OptOut = x: int | x > 5 witness *
  type Reference(!new) = x: int | x > 5 witness *
  type Synonym(0) = Compiled
  type WrongWitness(0) = x: int | x > 5 witness 5 // error
  type WrongZero(00) = x: int | x > 5 // error
  ghost const Constant: Ghost
}

module Client {
  import Types

  method Default<X(0)>() returns (x: X) { var a := new X[1]; x := a[0]; }
  ghost function Arbitrary<X(00)>(): X { var x: X :| true; x }

  method Uses() {
    var c := Default<Types.Compiled>();
    var z := Default<Types.Zero>();
    var s := Default<Types.Synonym>();
    ghost var g := Arbitrary<Types.Ghost>();
    ghost var n := Arbitrary<Types.CompiledNonempty>();
    ghost var o := Arbitrary<Types.ZeroNonempty>();
    assert false; // error
  }
}
