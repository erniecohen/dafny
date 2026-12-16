// RUN: %exits-with 4 %verify --prune-unreachable-declarations "%s" > "%t"
// RUN: %exits-with 4 %verify "%s" >> "%t"
// RUN: python3 "%repositoryRoot/.github/review/prune-unreachable-declarations.py" "%t.runs" "%binaryDir/Dafny.dll" "%repositoryRoot/Scripts/generate-import-closure.py" >> "%t"
// RUN: %diff "%s.expect" "%t"
// UNSUPPORTED: windows

// Issue 709 (https://github.com/erniecohen/dafny/issues/709): with --prune-unreachable-declarations, the
// translation of Leaf declares, from Shared, only what Leaf's declarations reach. Every proof below verifies with
// and without the option, and the vacuity control fails with and without it.

module Shared {
  datatype D = A | B(n: nat, next: D)
  function Size(d: D): nat {
    match d
    case A => 0
    case B(_, next) => 1 + Size(next)
  }
  function Unused(d: D): nat { 7 }
  const K := Size(B(2, A)) + 1
  type Small = x: int | 0 <= x < 10 witness 3
  newtype Byte = x: int | 0 <= x < 256
  trait T extends object {
    function F(): int
  }
  class C extends T {
    constructor () { }
    function F(): int { 3 }
  }
  class E extends T {
    constructor () { }
    function F(): int { 5 }
  }
  lemma SizeOfB(d: D)
    requires d.B?
    ensures Size(d) > 0
  { }
}

module Leaf {
  import Shared

  lemma SizeOfOne() ensures Shared.Size(Shared.B(0, Shared.A)) == 1 { }

  lemma Constant() ensures Shared.K == 2 { }

  lemma Subset(s: Shared.Small) ensures s < 10 { }

  lemma Newtype(b: Shared.Byte) ensures b as int < 256 { }

  lemma CallsLemma(d: Shared.D)
    requires d.B? && d.next.B?
    ensures Shared.Size(d) > 1
  {
    Shared.SizeOfB(d.next);
  }

  // Negative control: the axiom that relates T.F to C.F for an object of class C is emitted with C.F and
  // triggered on T.F. Leaf names T.F and class C, never C.F, so only the override edge keeps the axiom.
  lemma Override(t: Shared.T)
    requires t is Shared.C
    ensures t.F() == 3
  { }

  // Vacuity control.
  lemma Vacuous() ensures false { }
}
