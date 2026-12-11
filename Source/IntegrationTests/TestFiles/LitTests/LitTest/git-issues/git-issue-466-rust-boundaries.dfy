// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --general-traits=legacy "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-rust-boundaries.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module A {
  import B
  function Count(n: nat): nat { if n == 0 then 0 else B.Count(n-1) + 1 }
  class Store extends B.Marker {
    var value: int
    constructor (v: int) ensures value == v { value := v; }
    function Value(): int reads this { value }
  }
}
module B {
  import A
  trait Marker {
    const Token: int := 17
    function Value(): int reads this
  }
  function Count(n: nat): nat { if n == 0 then 0 else A.Count(n-1) + 1 }
}
module Client {
  import A import B
  method {:main} Main() {
    var store := new A.Store(42);
    var view: B.Marker := store;
    assert store.Value() == 42;
    print A.Count(6), " ", B.Count(7), " ", view.Value(), " ", view.Token, "\n";
  }
}
