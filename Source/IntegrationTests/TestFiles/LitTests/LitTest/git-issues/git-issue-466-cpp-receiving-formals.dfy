// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --general-traits=legacy --recursive-modules "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp-receiving-formals.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Receiving {
  type Positive = n: int | n > 0 witness 17
  class Holder<U> {
    var value: U
    constructor(u: U) { value := u; }
  }
  trait Tr<X> {
    function Value(): X reads this
  }
  class Tagged<X> extends Tr<X> {
    var value: X
    constructor(x: X) { value := x; }
    function Value(): X reads this { value }
  }
  class Mixed<A, B(0)> {
    var transported: A
    var defaulted: B
    constructor(a: A) { transported := a; }
  }
  type {:extern "struct"} Token<X(0)>

  method Pass<T(0)>(h: Holder<T>) returns (r: T)
    ensures r == h.value
  { r := h.value; }
  method ThroughTrait<T(0)>(h: Tr<T>) returns (r: T)
    ensures r == h.Value()
  { r := h.Value(); }
  method Array(h: Holder<array<int>>) returns (r: array<int>)
    ensures r == h.value
  { r := h.value; }
  method MixedPass<T(0)>(h: Mixed<T, Positive>) returns (r: T, p: Positive)
    ensures r == h.transported && p == h.defaulted
  { r, p := h.transported, h.defaulted; }
  // Opaque signatures transport the actual without requesting its default.
  method Opaque<T(0)>(h: Token<T>) {}

  method Main() {
    var holder := new Holder<bool>(true);
    var transported := Pass<bool>(holder); expect transported;
    var tagged := new Tagged<bool>(true);
    var through := ThroughTrait<bool>(tagged); expect through;
    var a := new int[1]; a[0] := 23;
    var arrays := new Holder<array<int>>(a);
    var original := Array(arrays); expect original == a && original[0] == 23;
    var mixed := new Mixed<array<int>, Positive>(a);
    var same, positive := MixedPass<array<int>>(mixed);
    expect same == a && positive == 17;
    var nonzero := new Holder<Positive>(31);
    var forwarded := Pass<Positive>(nonzero); expect forwarded == 31;
    print transported, " ", through, " ", original[0], " ", positive, " ", forwarded, "\n";
  }
}
