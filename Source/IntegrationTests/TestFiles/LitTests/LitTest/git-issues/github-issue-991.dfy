// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%s" > "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full --legacy-newtype-override-checks "%s" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-991-positive.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full --additional-axioms --allow-warnings "%S/Inputs/github-issue-991-positive.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-991-types.dfy" >> "%t"
// RUN: %exits-with 0 %resolve --type-system-refresh --general-newtypes --general-traits=full --legacy-newtype-override-checks "%S/Inputs/github-issue-991-types.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-991-hidden.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-991-refinement.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-newtypes --general-traits=full --legacy-elided-override-checks "%S/Inputs/github-issue-991-refinement.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --modular-termination "%S/Inputs/github-issue-991-bounds.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%S/Inputs/github-issue-991-axiom.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --additional-axioms --allow-warnings "%S/Inputs/github-issue-991-axiom.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --allow-warnings --library "%S/Inputs/github-issue-991-refinement.dfy" "%S/Inputs/github-issue-991-library.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full --legacy-no-modular-termination --prune-unreachable-declarations "%S/Inputs/github-issue-991-pruned.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/991): a newtype inherits the members of its base newtype, also
// as the implementations of the members of a trait that both extend.  The override check of such a member was made for
// the base newtype only.  A contract that depends on the type of "this" can hold there and fail for the derived newtype,
// as in module Lemma, which then proved false.  Now the check is made again for the derived newtype and reported there.
// Module DeclaredMember has the same fault without an inherited member: the override check evaluated a type test of the trait's
// "this" for the value of the newtype, not for the trait value it is converted to, where such a test has another answer.
// Under the hidden --legacy-newtype-override-checks, all of it verifies again.

module Lemma {
  trait Tr {
    lemma L() ensures this is Q
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {}
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: postcondition of Tr.L

  lemma False(a: QQ) ensures false {
    var t: Tr := a;
    t.L();
    assert !(t is Q);
  }
}

module Precondition {
  trait Tr {
    lemma L(n: int) requires this is Q ==> n > 0
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L(n: int) requires n > 0 {}
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: precondition of Q.L
}

module FunctionPostcondition {
  trait Tr {
    ghost function F(): int ensures F() == 2 ==> this is Q
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    ghost function F(): int { 2 }
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: postcondition of Tr.F
}

module Reads {
  class C { var f: int }
  trait Tr {
    ghost function F(o: C): int reads if this is Q then {o} else {} decreases {o}
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    ghost function F(o: C): int reads o decreases {o} { o.f }
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: reads clause of Q.F
}

module Modifies {
  class C { var f: int }
  trait Tr {
    method M(o: C) modifies if this is Q then {o} else {}
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    method M(o: C) modifies o { o.f := 3; }
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: modifies clause of Q.M
}

module Decreases {
  trait Tr {
    lemma L(n: nat) decreases if this is Q then n + 1 else n
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L(n: nat) decreases n + 1 {}
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: decreases clause of Q.L
}

module TwoState {
  trait Tr {
    twostate lemma L() ensures this is Q
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    twostate lemma L() {}
  }
  newtype QQ extends Tr = q: Q | q < 50 // error: postcondition of Tr.L
}

// Each newtype of a chain has its own values, with a subset type in between or not.
module Chain {
  trait Tr {
    lemma L() ensures this is Q || this is Q1
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {}
  }
  newtype Q1 extends Tr = Q
  newtype Q2 extends Tr = Q1 // error: postcondition of Tr.L
  type S = q: Q2 | q < 50
  newtype Q3 extends Tr = S // error: postcondition of Tr.L
}

// The derived newtype extends a trait that its base does not name.
module OtherTraits {
  trait Top {
    lemma L() ensures this is Q
  }
  trait Left extends Top {}
  trait Right extends Top {}
  newtype Q extends Left = x: int | 0 <= x < 100 {
    lemma L() {}
  }
  newtype QQ extends Right = Q // error: postcondition of Top.L
}

// The implementation is that of a trait of the base newtype.
module TraitImplementation {
  trait T1 {
    lemma L() ensures this is T2
  }
  trait T2 extends T1 {
    lemma L() {}
  }
  newtype Q extends T2 = x: int | 0 <= x < 100
  newtype QQ extends T1 = Q // error: postcondition of T1.L
}

module Generic {
  trait Tr<X> {
    lemma L(x: X) ensures this is Q<X>
  }
  newtype Q<Y> extends Tr<Y> = x: int | 0 <= x < 100 {
    lemma L(x: Y) {}
  }
  newtype QQ<Z> extends Tr<Z> = Q<Z> // error: postcondition of Tr.L
}

module DeclaredMember {
  trait Tr {
    lemma L() ensures this is QQ
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {} // error: postcondition of Tr.L
  }
  newtype QQ extends Tr = Q
}

// The base newtype and the trait are in another module, which says nothing else about them to its importers.
module Library {
  export
    provides Tr.L, Tr.F, Q.L, Q.F
    reveals Tr, Q
  trait Tr {
    ghost function F(): int
    lemma L() ensures F() == 2 ==> this is Q
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    ghost function F(): int { 2 }
    lemma L() {}
  }
}
module Client {
  import Library
  newtype QQ extends Library.Tr = Library.Q // error: postcondition of Tr.L
}
