// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// An opaque extreme predicate used to crash the verifier, as did an extreme predicate that is not recursive but has a
// {:fuel} attribute. An opaque extreme predicate P makes its prefix predicate P# opaque, and "reveal P()" reveals both.

module Definitions {
  opaque least predicate Even(x: int) { x == 0 || Even(x - 2) }
  least predicate {:opaque} EvenAttribute(x: int) { x == 0 || EvenAttribute(x - 2) }
  opaque least predicate EvenNat[nat](x: int) { x == 0 || EvenNat(x - 2) }
  opaque least predicate NotRecursive(x: int) { x == 0 }
  opaque greatest predicate Up(x: int) { x != 0 && Up(x + 1) }
  opaque greatest predicate UpNat[nat](x: int) { x != 0 && UpNat(x + 1) }
  least predicate Transparent(x: int) { x == 0 || Transparent(x - 2) }

  lemma Revealed()
    ensures Even(0) && EvenAttribute(0) && EvenNat(0) && NotRecursive(0) && Transparent(0) && !Up(0) && !UpNat(0)
  {
    reveal Even(), EvenAttribute, EvenNat(), NotRecursive(), Up(), UpNat();
  }
  lemma HiddenEven() ensures Even(0) {}  // error
  lemma HiddenEvenAttribute() ensures EvenAttribute(0) {}  // error
  lemma HiddenEvenNat() ensures EvenNat(0) {}  // error
  lemma HiddenNotRecursive() ensures NotRecursive(0) {}  // error
  lemma HiddenUp() ensures !Up(0) {}  // error
  lemma HiddenUpNat() ensures !UpNat(0) {}  // error
  lemma Vacuity() ensures false
  {  // error
    reveal Even(), EvenAttribute(), EvenNat(), NotRecursive(), Up(), UpNat();
  }
}

module PrefixPredicates {
  import opened Definitions

  // How P and P# are related does not depend on the body of P
  lemma ToEven(k: ORDINAL, x: int) requires Even#[k](x) ensures Even(x) {}
  lemma ToEvenNat(k: nat, x: int) requires EvenNat#[k](x) ensures EvenNat(x) {}
  lemma FromEven(x: int) requires Even(x) ensures exists k: ORDINAL :: Even#[k](x) {}
  lemma FromUp(k: ORDINAL, x: int) requires Up(x) ensures Up#[k](x) {}
  lemma Zero(x: int) ensures !Even#[0](x) && !EvenNat#[0](x) && Up#[0](x) && UpNat#[0](x) {}
  lemma Limit(k: ORDINAL, x: int)
    requires k.IsLimit && Even#[k](x)
    ensures exists j: ORDINAL :: j < k && Even#[j](x)
  {}

  lemma Revealed() ensures Even#[1](0) && EvenNat#[1](0) && !Up#[1](0) && !UpNat#[1](0) {
    reveal Even(), EvenNat(), Up(), UpNat();
  }
  lemma Unfolded(k: nat, x: int)
    requires EvenNat#[k](x)
    ensures 0 < k && (x == 0 || EvenNat#[k - 1](x - 2))
  {
    reveal EvenNat();
  }
  lemma HiddenEven() ensures Even#[1](0) {}  // error
  lemma HiddenEvenNat() ensures EvenNat#[1](0) {}  // error
  lemma HiddenUp() ensures !Up#[1](0) {}  // error
  lemma HiddenUpNat() ensures !UpNat#[1](0) {}  // error
  lemma HiddenUnfolded(k: nat, x: int)
    requires EvenNat#[k](x)
    ensures x == 0 || EvenNat#[k - 1](x - 2)
  {}  // error
  lemma Vacuity(k: ORDINAL, x: int) requires k.IsLimit && Even#[k](x) && Up#[k](1) ensures false {  // error
    reveal Even(), Up();
  }
}

module ExtremeLemmas {
  import opened Definitions

  // The body of an extreme lemma is not checked where _k is a limit ordinal, so that case has to hold without the "reveal"
  least lemma Even0(x: int) requires Even(x) ensures 0 <= x { reveal Even(); if x != 0 { Even0(x - 2); } }
  least lemma Even1[nat](x: int) requires EvenNat(x) ensures 0 <= x { reveal EvenNat(); if x != 0 { Even1(x - 2); } }
  least lemma Even2(x: int) requires Even(x) ensures 0 <= x { reveal Even(); }
  least lemma {:induction false} Even3(x: int) requires Even(x) ensures 0 <= x {
    reveal Even();
    if x != 0 { Even3(x - 2); }
  }
  greatest lemma Up0(x: int) requires 0 < x ensures Up(x) { reveal Up(); Up0(x + 1); }
  greatest lemma Up1[nat](x: int) requires 0 < x ensures UpNat(x) { reveal UpNat(); Up1(x + 1); }

  least lemma HiddenEven(x: int) requires Even(x) ensures 0 <= x {}  // error
  least lemma HiddenEvenNat[nat](x: int) requires EvenNat(x) ensures 0 <= x {}  // error
  greatest lemma HiddenUp(x: int) requires 0 < x ensures Up(x) { HiddenUp(x + 1); }  // error
  least lemma Wrong(x: int) requires Even(x) ensures x < 4 { reveal Even(); if x != 0 { Wrong(x - 2); } }  // error
}

module Mutual {
  opaque least predicate Even(x: int) { x == 0 || Odd(x - 1) }
  least predicate Odd(x: int) { Even(x - 1) }
  lemma Revealed() ensures Even(0) && Odd(1) { reveal Even(); }
  lemma Hidden() ensures Odd(1) {}  // error
  least lemma EvenLemma(x: int) requires Even(x) ensures 0 <= x && x % 2 == 0 {
    reveal Even();
    if x != 0 { OddLemma(x - 1); }
  }
  least lemma OddLemma(x: int) requires Odd(x) ensures 0 <= x && x % 2 == 1 { EvenLemma(x - 1); }

  ghost function Handle(): int -> bool { x => Even(x) }
  lemma RevealedValue() ensures (var f: int ~> bool := Even; f(0)) { reveal Even(); }
  lemma HiddenValue() ensures (var f: int ~> bool := Even; f(0)) {}  // error
}

module Members {
  datatype List<T> = Nil | Cons(head: T, tail: List<T>) {
    opaque least predicate Finite() { Nil? || tail.Finite() }
    static opaque least predicate FiniteStatic(list: List<T>) { list.Nil? || FiniteStatic(list.tail) }
  }
  opaque least predicate In<T>(x: T, list: List<T>) { list.Cons? && (list.head == x || In(x, list.tail)) }
  class Node {
    var next: Node?
    opaque least predicate Reaches(n: Node) reads * { this == n || (next != null && next.Reaches(n)) }
    static opaque greatest predicate Infinite[nat](n: Node) reads * { n.next != null && Infinite(n.next) }
    lemma Self() ensures Reaches(this) { reveal Reaches(); }
    lemma HiddenSelf() ensures Reaches(this) {}  // error
  }

  lemma InRevealed<T>(x: T) ensures In(x, Cons(x, Nil)) { reveal In(); }
  lemma InHidden<T>(x: T) ensures In(x, Cons(x, Nil)) {}  // error
  lemma AllFinite(list: List<int>) ensures list.Finite() && List<int>.FiniteStatic(list) {
    reveal list.Finite();
    reveal List<int>.FiniteStatic();
    if list.Cons? { AllFinite(list.tail); }
  }
  lemma FiniteHidden() ensures List<int>.Nil.Finite() {}  // error
  least lemma NotEmpty<T>(x: T, list: List<T>) requires In(x, list) ensures list.Cons? { reveal In(); }
}

module OtherModule {
  import M = Members
  lemma Reaches(n: M.Node) ensures n.Reaches(n) { reveal n.Reaches(); }
  lemma HiddenReaches(n: M.Node) ensures n.Reaches(n) {}  // error
  lemma Infinite(n: M.Node) requires M.Node.Infinite(n) ensures n.next != null { reveal M.Node.Infinite(); }
  lemma HiddenInfinite(n: M.Node) requires M.Node.Infinite(n) ensures n.next != null {}  // error
  least lemma NotEmpty(x: int, list: M.List<int>) requires M.In(x, list) ensures list.Cons? { reveal M.In(); }
  least lemma HiddenNotEmpty(x: int, list: M.List<int>) requires M.In(x, list) ensures list.Cons? {}  // error
}

module Provider {
  export provides Opaque
  export Reveals reveals Opaque
  opaque least predicate Opaque(x: int) { x == 0 || Opaque(x - 1) }
}
module ClientOfProvides {
  import Provider
  lemma Hidden() ensures Provider.Opaque(0) {}  // error
  least lemma Trivial(x: int) requires Provider.Opaque(x) ensures true {}
}
module ClientOfReveals {
  import Provider`Reveals
  lemma Revealed() ensures Provider.Opaque(0) { reveal Provider.Opaque(); }
  lemma Hidden() ensures Provider.Opaque(0) {}  // error
}

module Traits {
  trait T {
    opaque least predicate P(x: int)
    least predicate Q(x: int)
    opaque least predicate Inherited(x: int) { x == 0 || Inherited(x - 1) }
  }
  class C extends T {
    constructor() {}
    opaque least predicate P(x: int) { x == 0 || P(x - 1) }
    opaque least predicate Q(x: int) { x == 0 || Q(x - 1) }
  }
  lemma Revealed(c: C) ensures c.P(0) && c.Q(0) && c.Inherited(0) {
    reveal c.P();
    reveal c.Q();
    reveal c.Inherited();
  }
  lemma HiddenP(c: C) ensures c.P(0) {}  // error
  lemma HiddenQ(c: C) ensures c.Q(0) {}  // error
  lemma HiddenInherited(c: C) ensures c.Inherited(0) {}  // error
}

abstract module Refined {
  least predicate P(x: int) { x == 0 || P(x - 1) }
  least predicate NoBody[nat](x: int)
  greatest predicate G(x: int) { x != 0 && G(x + 1) }
  least predicate StaysTransparent(x: int) { x == 0 || StaysTransparent(x - 1) }
  opaque least predicate StaysOpaque(x: int) { x == 0 || StaysOpaque(x - 1) }
  lemma Transparent() ensures P(0) && !G(0) {}
}
module Refining refines Refined {
  opaque least predicate P ...
  opaque least predicate NoBody[nat](x: int) { x == 0 || NoBody(x - 1) }
  opaque greatest predicate G ...
  least predicate StaysTransparent ...
  lemma Revealed() ensures P(0) && NoBody(0) && !G(0) && StaysTransparent(0) && StaysOpaque(0) {
    reveal P(), NoBody(), G(), StaysOpaque();
  }
  lemma HiddenP() ensures P(0) {}  // error
  lemma HiddenNoBody() ensures NoBody(0) {}  // error
  lemma HiddenG() ensures !G(0) {}  // error
  lemma HiddenStaysOpaque() ensures StaysOpaque(0) {}  // error
}

module Fuel {
  least predicate {:fuel 2,3} OnPredicate(x: int) { x == 0 }
  least predicate OnLemma(x: int) { x == 0 }
  opaque least predicate {:fuel 2,3} Opaque(x: int) { x == 0 }
  lemma UsesOnPredicate() ensures OnPredicate(0) && OnPredicate#[1](0) {}
  lemma {:fuel OnLemma,2,3} UsesOnLemma() ensures OnLemma(0) && OnLemma#[1](0) {}
  lemma Revealed() ensures Opaque(0) { reveal Opaque(); }
  lemma Hidden() ensures Opaque(0) {}  // error
  lemma {:fuel OnLemma,2,3} Vacuity() ensures false { reveal Opaque(); }  // error
}
