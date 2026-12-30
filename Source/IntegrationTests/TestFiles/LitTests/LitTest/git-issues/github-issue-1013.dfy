// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%s" > "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full --legacy-newtype-override-checks "%s" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --lemma-bindings "%S/Inputs/github-issue-1013-uses.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full --lemma-bindings --allow-warnings "%S/Inputs/github-issue-1013-positive.dfy" >> "%t"
// NONUNIFORM: Compares the verifier with two compilers; the default values are substituted before the compiler is chosen
// RUN: %exits-with 0 %run --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-1013-run.dfy" >> "%t"
// RUN: %exits-with 0 %run --target:py --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-1013-run.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --extended-newtype-bases "%S/Inputs/github-issue-1013-datatypes.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --modular-termination "%S/Inputs/github-issue-1013-bounds.dfy" >> "%t"
// RUN: %exits-with 4 %verify --standard-libraries --decreases-orders "%S/Inputs/github-issue-1013-order.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1013): where the body or the contract of a member of a trait is
// used for a receiver of a newtype, "this" was replaced by the value of the newtype, whose representation it shares with
// its base type.  A type test "this is Q" was then evaluated on the representation, and was true for a QQ, although the
// trait value made from a QQ is not a Q.  Module Body proved false.  Now "this" is replaced by the trait value.
// Each lemma, function and method called N must fail here.  Under the hidden --legacy-newtype-override-checks, all of
// it verifies again.

// The body of a function, which is used when an assertion is split.
module Body {
  trait Tr {
    predicate IsQ() { this is Q }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  lemma N() ensures false {
    var qq: QQ := 3;
    assert qq.IsQ();
    var t: Tr := qq;
    assert t.IsQ();
    assert !(t is Q);
  }
}

// The body of a function that is given by a method, and one with a named result.
module OtherBodies {
  trait Tr {
    function B(): bool { this is Q } by method { return this is Q; }
    function H(): (b: bool) ensures b == (this is Q) { this is Q }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  lemma NB(qq: QQ) { assert qq.B(); }
  lemma NH(qq: QQ) { assert qq.H(); }
}

// The precondition of a function, of a function by method, and of a twostate function.
module Precondition {
  trait Tr {
    function F(): int requires this is Q { 1 }
    function G(): int requires this is Q { 1 } by method { return 1; }
    twostate predicate T() requires this is Q { true }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  method NF(qq: QQ) { var x := qq.F(); }
  method NG(qq: QQ) { var x := qq.G(); }
  method NT(qq: QQ) { ghost var x := qq.T(); }
}

// A precondition made by {:autoReq}, of a function of the trait and of one that calls it.
module AutoReq {
  trait Tr {
    function F(): int requires this is Q { 1 }
    function {:autoReq} H(): int { F() }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  function {:autoReq} K(qq: QQ): int { qq.F() }
  method NH(qq: QQ) { var x := qq.H(); }
  method NK(qq: QQ) { var x := K(qq); }
}

// The override check of a declared member, where the contract of the trait calls a function of the trait.
module Override {
  trait Tr {
    predicate IsQ() { this is Q }
    lemma M() ensures IsQ()
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 { lemma M() {} }
  newtype QQ extends Tr = x: int | 0 <= x < 50 {
    lemma M() {} // error here
  }
}

// The frames of a function and of a method.
module Frames {
  class O { var f: int }
  trait Tr {
    function F(o: O): int reads if this is Q then {} else {o} { 0 }
    method M(o: O) modifies if this is Q then {} else {o} {}
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  function NF(qq: QQ, o: O): int { qq.F(o) }
  method NM(qq: QQ, o: O) { qq.M(o); }
}

// A termination metric.  The metric of L is (1, 0) for a QQ, so L and N call each other forever.
module Termination {
  trait Tr {
    lemma L() ensures this is Q
      decreases if this is Q then 0 else 1, 0
    {
      if !(this is Q) { var qq: QQ := 3; N(qq); }
    }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  lemma N(qq: QQ) ensures false decreases 0, 1 { qq.L(); var t: Tr := qq; assert !(t is Q); }
}

// The default value of a parameter.
module DefaultValue {
  trait Tr {
    function D(b: bool := this is Q): bool { b }
    method M(b: bool := this is Q) returns (r: bool) ensures r == b { r := b; }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  lemma ND(qq: QQ) { assert qq.D(); }
  method NM(qq: QQ) { var r := qq.M(); assert r; }
}

// A receiver of a subset type, a member of a parent trait, and type parameters.
module Generic {
  trait Par<X> {
    predicate IsQ() { this is Q<X> }
    function F(): int requires this is Q<X> { 1 }
  }
  trait Tr<Y> extends Par<Y> {
    predicate Two() { IsQ() }
  }
  newtype Q<Z> extends Tr<Z> = x: int | 0 <= x < 100
  newtype QQ<Z> extends Tr<Z> = q: Q<Z> | q < 50
  type Sub = q: QQ<bool> | q < 10
  lemma NI(s: Sub) { assert s.IsQ(); }
  lemma NT(s: Sub) { assert s.Two(); }
  lemma NF(s: Sub) { var x := s.F(); }
}

// A newtype that does not extend the trait inherits the member from its base type.
module NotExtending {
  trait Tr {
    predicate IsQ() { this is Q }
    function F(): int requires this is Q { 1 }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  newtype Third = q: QQ | q < 10
  lemma NI(s: Third) { assert s.IsQ(); }
  lemma NF(s: Third) { var x := s.F(); }
}
