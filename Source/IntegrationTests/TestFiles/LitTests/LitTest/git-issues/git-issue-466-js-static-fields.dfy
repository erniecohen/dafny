// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts --verify-included-files "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-static-fields.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-466-stage7-library.dfy"

module StaticA {
  import StaticB
  function Count(n: nat): nat { if n == 0 then 0 else 1 + StaticB.Count(n-1) }
  const {:extern "NativeOwner.Values", "first"} First: int
}
module StaticB {
  import StaticC
  function Count(n: nat): nat { if n == 0 then 0 else 1 + StaticC.Count(n-1) }
  class {:extern "NativeOwner.Types", "Imported"} Imported {
    static const {:extern "NativeOwner.Values", "second"} Second: int
  }
  class Holder {
    static const {:extern "NativeOwner.Values", "second"} Second: int
    static const {:extern "OtherOwner.Values", "second"} Other: int
    static function Read(): int { Second }
  }
  class Generic<T(0)> {
    static const {:extern "NativeOwner.Generic", "zero"} Zero: T
  }
}
module StaticC { import StaticA function Count(n: nat): nat { if n == 0 then 0 else 1 + StaticA.Count(n-1) } }
module StaticRefined refines StaticB { }
abstract module StaticAbstract refines StaticB { }
module StaticFinal refines StaticAbstract { }
// CLIENT
module Checks {
  import StaticA import StaticB import StaticRefined import StaticFinal
  import A import B import C import Refined
  method {:main} Main() {
    print A.Count(6), " ", B.Count(7), " ", C.Count(8), "\n";
    print A.Start, " ", B.Middle, " ", C.Last, " ", A.End, "\n";
    var tree := A.Node(B.Branch(A.Leaf(42)));
    print tree.child.tree.value, "\n";
    var boxes := new B.Box[1];
    print boxes[0].p.n, "\n";
    var counter: A.Counter := new B.Implementation();
    print counter.Eval(4), " ", Refined.Count(3), "\n";

    assert StaticB.Holder.Read() == StaticB.Holder.Second;
    assert StaticRefined.Holder.Read() == StaticRefined.Holder.Second;
    assert StaticFinal.Holder.Read() == StaticFinal.Holder.Second;
    print StaticA.First, " ", StaticB.Holder.Second, " ", StaticRefined.Holder.Read(), " ", StaticFinal.Holder.Read(), "\n";
    print StaticB.Generic<int>.Zero, " ", StaticA.Count(9), "\n";
    var leaf := StaticFinal.Generic<A.Tree<int>>.Zero;
    print leaf.Leaf?, " ";
    if leaf.Leaf? { print leaf.value; } else { print -1; }
    print "\n";
    print StaticB.Imported.Second, " ", StaticB.Holder.Other, "\n";
  }
}
