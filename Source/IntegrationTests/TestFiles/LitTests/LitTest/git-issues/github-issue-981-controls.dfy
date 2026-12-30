// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Controls for https://github.com/erniecohen/dafny/issues/981 : what a witness may use

module Accepted {
  datatype D = D(f: int) {
    invariant f > 0
    witness W()
    function Get(): int { f }
    lemma Positive() ensures Get() > 0 { }
  }
  // the function converts a raw D to a D, and uses the invariant of the result
  function W(): D { var r: raw D := D(1); var d: D := r; d.Positive(); D(d.Get() + r.Get()) }

  // the witness uses that another type has a value, and quantifies over a collection
  datatype E = E(d: D, s: seq<D>) {
    invariant d.f == 1
    ghost witness V()
  }
  ghost function V(): E { var o: D := D(1); var d: D :| d.f == 1; assert forall x: D <- [d] :: x.f == 1; E(d, [d]) }

  datatype T = T(x: int) {
    invariant x >= 0
    witness Mk(4)
    static function Mk(n: nat): T { T(n) }
  }
  datatype U = U(x: int) {
    invariant x >= 0
    witness U.Default
    static const Default: U := U(3)
  }
  datatype F = F(x: int) {
    invariant x >= 0
    witness (var g := (n: nat) => F(n); g(3))
  }
  datatype H = H(x: int) {
    invariant x >= 0
    witness (var g: H -> int := (h: H) => h.x + 1; H(g(H(4))))
  }
  class Cell { var i: I constructor(i: I) { this.i := i; } }
  datatype I = I(x: int) {
    invariant x >= 0
    ghost witness (ReadHeap(); I(1))
  }
  lemma ReadHeap() { forall c: Cell ensures c.i.x >= 0 { var i := c.i; } }
  datatype G<X(00)> = G(x: X) {
    invariant true
    ghost witness G(var x: X :| true; x)
  }
}

module Failing {
  datatype D = D(f: int) {
    invariant f > 0
    witness D(0)                                       // error
  }
  lemma Vacuity() ensures false { var d: D :| true; }  // error
}
