// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --general-traits=legacy --allow-external-contracts "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-rust-crate-linking.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module A {
  import B
  function Count(n: nat): nat { if n == 0 then 0 else B.Count(n-1) + 1 }
}
module {:extern "NativeOwners"} B {
  import A
  trait Root<T> {
    var value: T
    var enabled: bool
    const saved: T
    const Computed: int := 17
    function Read(): T reads this { value }
    method Write(v: T) modifies this`value ensures value == v { value := v; }
  }
  class {:extern "NativeStore"} {:rust_trait_storage "external"} Store<T> extends Root<T> {
    ghost function Erased(): int { 42 }
    constructor {:extern} (v: T) ensures value == v && saved == v && !enabled
  }
  class {:extern "NativeFlags"} {:rust_trait_storage "external"} Flags extends Root<bool> {
    constructor {:extern} (v: bool) ensures value == v && saved == v && !enabled
  }
  function Count(n: nat): nat { if n == 0 then 0 else A.Count(n-1) + 1 }
}
module Client {
  import A import B
  method {:main} Main() {
    var store := new B.Store<seq<int>>([41]);
    var root: B.Root<seq<int>> := store;
    root.Write([42, 43]);
    root.enabled := true;
    assert store.value == [42, 43] && root.saved == [41] && store.enabled;
    print root.Read(), " ", store.saved, " ", root.Computed, " ", A.Count(6), " ", root.enabled, "\n";
    var flag := new B.Flags(false);
    var flagRoot: B.Root<bool> := flag;
    flagRoot.Write(true);
    assert flag.value && !flag.saved;
    print flag.value, " ", flag.saved, "\n";
    var plus: int -> int := n => n + 1;
    var callable := new B.Store<int -> int>(plus);
    var callRoot: B.Root<int -> int> := callable;
    callRoot.value := n => n + 2;
    assert callable.value(4) == 6 && callable.saved(4) == 5;
    print callable.value(4), " ", callable.saved(4), "\n";
    var holder := new B.Store<B.Root<bool>>(flagRoot);
    var held := holder.value;
    held.Write(false);
    assert !flag.value;
    print flag.value, "\n";
  }
}
