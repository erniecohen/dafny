// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --general-traits=legacy "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-rust-trait-storage.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Ancestor {
  trait Root<T> {
    var value: T
    const saved: T
    const token: int
    const Computed: int := 17
    function Read(): T reads this { value }
    method Write(v: T) modifies this`value ensures value == v { value := v; }
  }
}
module A {
  import B
  import Ancestor
  trait Left<T> extends Ancestor.Root<T> { }
  trait Right<T> extends Ancestor.Root<T> { }
  trait Both<T> extends Left<T>, Right<T> {
    method Exchange(v: T) returns (previous: T)
      modifies this ensures previous == old(value) && value == v
    { previous := value; value := v; }
  }
  function Count(n: nat): nat { if n == 0 then 0 else B.Count(n-1) + 1 }
}
module B {
  import A
  class Store<T> extends A.Both<T> {
    var own: int
    constructor (v: T, take: bool)
      ensures value == v && saved == v && token == 7 && own == 9
    {
      if take { value := v; } else { value := v; }
      saved, token, own := v, 7, 9;
      new;
      var view: A.Both<T> := this;
      view.Write(v);
    }
  }
  class Callable extends A.Left<int -> int> {
    constructor(v: int -> int) ensures value == v && saved == v && token == 13 {
      value, saved, token := v, v, 13;
    }
  }
  class Flags extends A.Left<bool> {
    constructor (v: bool) ensures value == v && saved == v && token == 11 {
      value, saved, token := v, v, 11;
    }
  }
  function Count(n: nat): nat { if n == 0 then 0 else A.Count(n-1) + 1 }
}
module Refined refines B { }
module Client {
  import Refined
  import A import B import Ancestor
  method {:main} Main() {
    var store := new B.Store<seq<int>>([41], true);
    var root: Ancestor.Root<seq<int>> := store;
    var both: A.Both<seq<int>> := store;
    var alias := store;
    assert root.Read() == [41] && root.saved == [41] && root.token == 7;
    root.Write([42, 43]);
    var previous := both.Exchange([44]);
    assert previous == [42, 43] && alias.value == [44] && root.saved == [41];
    print previous, " ", alias.value, " ", root.saved, " ", root.token, " ", root.Computed, " ", store.own, "\n";
    var flag := new Refined.Flags(false);
    var flagRoot: Ancestor.Root<bool> := flag;
    flagRoot.value := true;
    assert flag.value && !flag.saved;
    print flag.value, " ", flag.saved, " ", A.Count(6), "\n";
    var plus: int -> int := n => n + 1;
    var callable := new B.Callable(plus);
    var callRoot: Ancestor.Root<int -> int> := callable;
    assert callRoot.value(4) == 5;
    callRoot.value := n => n + 2;
    assert callable.value(4) == 6 && callable.saved(4) == 5;
    print callable.value(4), " ", callable.saved(4), "\n";
    var holder := new B.Store<Ancestor.Root<bool>>(flagRoot, true);
    var held := holder.value;
    held.Write(false);
    assert !flag.value;
    print flag.value, "\n";
  }
}
