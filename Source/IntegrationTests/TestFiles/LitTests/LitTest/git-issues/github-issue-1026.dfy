// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Regression (https://github.com/erniecohen/dafny/issues/1026): the verifier stopped with an internal error if {:autoReq} copied a
// precondition from a generic parent trait, because the type parameters of the trait were not replaced.

module Issue {
  trait P<X> { function F(): int requires this is Q<X> { 1 } }
  newtype Q<X> extends P<X> = x: int | 0 <= x < 100
  function {:autoReq} K(q: Q<bool>): int { q.F() }
  method Caller() { assert K(3) == 1; }
}

module Chain {
  trait P<X, W> { function F(): int requires this is Q<X, W> { 1 } }
  trait R<Y(00)> extends P<seq<Y>, Y> { }
  newtype Q<X, W> extends P<X, W> = x: int | 0 <= x < 100
  newtype Q2<X(00)> extends R<X> = x: int | 0 <= x < 100
  function {:autoReq} K(q: Q<bool, int>): int { q.F() }
  function {:autoReq} K2(q: Q2<bool>): int { q.F() }
  function {:autoReq} K3<Z>(q: Q<Z, int>): int { q.F() }
  function {:autoReq} K4<Z(00)>(r: R<Z>): int { r.F() }
  method T() { assert K(3) == 1; var k := K3<int>(4); }
}
module Uses {
  trait P<X(==), V> {
    function Id(x: X): X { x }
    predicate Good(x: X) { true }
    function Q1(s: seq<X>): int requires forall x: X :: x in s ==> Good(x) { 1 }
    function Q2(s: seq<X>): int requires ((x: X) => x in s) == ((x: X) => x in s) { 1 }
    function Q3(s: set<X>): int requires (set x: X | x in s) == s { 1 }
    function Q4(s: seq<X>): int requires s != [] ==> var x: X := s[0]; Good(x) { 1 }
    function Q5(s: seq<X>): int requires s != [] ==> Id(s[0]) == s[0] && this.Id(s[0]) == s[0] { 1 }
    function Q6<W>(s: seq<W>, m: map<X, W>): int requires s == [] || (forall x: X, w: W :: x in m && m[x] == w ==> w in s) { 1 }
    function Ids(s: seq<X>): seq<X> { s }
    function Q9(s: seq<X>): int requires s != [] ==> Ids(s)[0] == s[0] { 1 }
    static predicate Sg(x: X) { true }
    static function S(s: seq<X>): int requires s == [] || Sg(s[0]) requires forall x: X :: x in s ==> Sg(x) { 1 }
    const c: seq<X>
    function Q7(): int requires |c| <= 1000000 || c != [] { 1 }
    function Q8(x: X): int requires this is P<X, V> && (x as X) == x requires var f := (y: X) => y == x; f(x) requires exists s: seq<X> :: s in [[x]] && |s| == 1 { 1 }
  }
  class C<Y(==)> extends P<map<int, Y>, Y> { constructor () { c := []; } }
  datatype D<Y(00,==)> extends P<Y, seq<Y>> = D
  trait PP<Z(00,==)> extends P<seq<Z>, Z> { }
  datatype E<Y(00,==)> extends PP<Y> = E(y: int) 
  function {:autoReq} C1(o: C<bool>, s: seq<map<int, bool>>): int reads o { o.Q1(s) + o.Q2(s) + o.Q4(s) + o.Q5(s) + o.Q6<real>([], map[]) + o.Q7() + o.Q8(map[]) }
  function {:autoReq} D1(o: D<bool>, s: seq<bool>, t: set<bool>): int { o.Q1(s) + o.Q2(s) + o.Q3(t) + o.Q4(s) + o.Q5(s) + o.Q6<real>([], map[]) + o.Q7() + o.Q8(true) + o.Q9(s) }
  function {:autoReq} E1(o: E<bool>, s: seq<seq<bool>>, t: set<seq<bool>>): int { o.Q1(s) + o.Q2(s) + o.Q3(t) + o.Q4(s) + o.Q5(s) + o.Q6<real>([], map[]) + o.Q7() + o.Q8([]) }
  function {:autoReq} T1(s: seq<bool>): int { P<bool, int>.S(s) + D<bool>.S(s) + C<int>.S([]) + E<int>.S([]) }
  lemma {:autoReq} L(o: D<bool>, s: seq<bool>) requires o.Q1(s) == o.Q1(s) { }
}

// The copied precondition is about the type arguments of the receiver.
module Violations {
  trait P<X(!new), W> {
    ghost function F(s: seq<X>): int requires forall x: X, y: X | x in s && y in s :: x == y { 1 }
  }
  datatype D<Y(!new)> extends P<seq<Y>, Y> = D
  ghost function {:autoReq} K(d: D<bool>, s: seq<seq<bool>>): int { d.F(s) }
  method Good() { ghost var k := K(D, [[true], [true]]); }
  method Bad() { ghost var k := K(D, [[true], [false]]); } // error: precondition
  method Vacuity(d: D<bool>, s: seq<seq<bool>>) { ghost var k := if |s| <= 1 then K(d, s) else 0; assert false; } // error
}
