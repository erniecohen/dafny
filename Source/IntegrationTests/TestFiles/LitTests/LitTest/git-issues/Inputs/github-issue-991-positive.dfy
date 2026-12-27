// Inherited implementations that meet the contracts of the trait for the derived newtype too.
trait Base<X> {
  function G(): int
  lemma Z() ensures G() >= 0
}
trait Tr<X> extends Base<X> {
  function F(x: X, n: nat): int requires n > 3 ensures F(x, n) > 0 decreases n, 5
  predicate P(o: object) reads o
  twostate predicate TS(o: object) reads o
  twostate lemma TL(o: object) ensures TS(o) ==> G() > 3
  method M(a: array<int>, n: nat) returns (r: int)
    requires a.Length > 0
    requires G() >= 0
    modifies a
    ensures r > G()
    decreases n
  least predicate LP(n: nat)
  lemma This(s: set<Tr<X>>) requires this in s ensures exists t :: t in s && t == this
  method Poly<U>(u: U) returns (r: U) ensures r == u
}
newtype Q<Y> extends Tr<Y> = x: int | 0 <= x < 100 {
  function G(): int { this as int }
  lemma Z() ensures G() == this as int {}
  function F(x: Y, n: nat): int ensures F(x, n) > 0 decreases n, 4 { 1 + this as int }
  predicate P(o: object) reads o { this as int > 3 }
  twostate predicate TS(o: object) reads o { this as int > 3 }
  twostate lemma TL(o: object) ensures TS(o) == (this as int > 3) {}
  method M(a: array<int>, n: nat) returns (r: int)
    requires a.Length > 0
    modifies a
    ensures r == G() + 1
    decreases n
  {
    r := this as int + 1;
    a[0] := 3;
  }
  least predicate LP(n: nat) { n == 0 || LP(n - 1) }
  lemma This(s: set<Tr<Y>>) {}
  method Poly<U>(u: U) returns (r: U) ensures r == u { r := u; }
}
type S<Y> = q: Q<Y> | q < 70
newtype Q1<Z> extends Tr<Z> = q: S<Z> | q < 50
newtype Q2 extends Tr<int> = q: Q1<int> | q < 40
newtype Q3 extends Base<int> = q: Q1<int> | q < 40

// As a component of a decreases clause, "this" is the value of the newtype on both sides.
module DecreasesThis {
  trait Tr {
    function F(n: nat): int decreases this, n
    lemma L() decreases this
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    function F(n: nat): int decreases this, n { if n == 0 then 0 else F(n - 1) }
    lemma L() decreases this { if this > 0 { (this - 1).L(); } }
  }
  newtype QQ extends Tr = q: Q | q < 50
}

// The trait names the result, and the inherited function says the same about its own call (F) or only by its body (G).
module NamedResult {
  trait Tr {
    function F(x: int): (r: int) ensures r > 0
    function G(): (r: int) ensures this is QQ ==> r == 2
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    function F(x: int): int ensures F(x) > 0 { 1 }
    function G(): int { 2 }
  }
  newtype QQ extends Tr = q: Q | q < 50
}

module NotVerified {
  trait Tr {
    lemma L() ensures this is Q
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {}
  }
  newtype {:verify false} QQ extends Tr = Q
}
