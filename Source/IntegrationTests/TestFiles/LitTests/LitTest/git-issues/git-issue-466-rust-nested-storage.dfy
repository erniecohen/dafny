// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --general-traits=legacy --allow-external-contracts "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-rust-nested-storage.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module Fields {
  trait Root<T> {
    var value: T
    method Set(v: T) modifies this`value ensures value == v { value := v; }
  }
}
module A {
  import Peer
  function Count(n: nat): nat { if n == 0 then 0 else Peer.Count(n-1) + 1 }
}
module {:extern "B.Inner"} Peer {
  import A import Fields
  class {:extern "NativeOwners", "NativeStore"} {:rust_trait_storage} Store<T> extends Fields.Root<T> {
    constructor {:extern} (v: T) ensures value == v
  }
  function Count(n: nat): nat { if n == 0 then 0 else A.Count(n-1) + 1 }
}
module {:extern "B"} Parent {
  import Peer
  function Read(s: Peer.Store<int>): int reads s { s.value }
}
module Client {
  import Peer import Parent import Fields import A
  method {:main} Main() {
    var store := new Peer.Store<int>(7);
    assert Parent.Read(store) == 7;
    var root: Fields.Root<int> := store;
    root.Set(11);
    assert Parent.Read(store) == 11;
    print Parent.Read(store), " ", A.Count(4), "\n";
  }
}
