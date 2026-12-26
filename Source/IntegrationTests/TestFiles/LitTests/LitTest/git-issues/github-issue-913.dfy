// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// How `decreases to` and `nonincreases to` compare values of a type parameter, an abstract type or an opaquely
// exported type depends on the actual type. A proof that does not know that type must not conclude that values are
// unordered: the conclusion would be used where the type is known. Every lemma named Unknown... must fail. The
// lemmas named Use... show what each would give; they verify, given the false lemma that they call.

module TypeParameters {
  ghost predicate P<T>(a: T, b: T) { a decreases to b }
  lemma UnknownP<T>(a: T, b: T) ensures !P(a, b) {}  // error
  lemma UseP() ensures false { UnknownP<int>(2, 1); assert P<int>(2, 1); }

  ghost predicate N<T>(a: T, b: T) { a nonincreases to b }
  lemma UnknownN<T>(a: T, b: T) requires a != b ensures !N(a, b) {}  // error
  lemma UseN() ensures false { UnknownN<int>(2, 1); assert N<int>(2, 1); }

  // The other polarity: nothing says that values of an unknown type are ordered.
  lemma UnknownOrdered<T>(a: T, b: T) requires a != b ensures P(a, b) {}  // error
  lemma UnknownTotal<T>(a: T, b: T) ensures N(a, b) || N(b, a) {}  // error
}

module DifferentTypes {
  // Two type parameters can have the same instance, and one can have the type of the other value.
  ghost predicate P<T, U>(a: T, b: U) { a decreases to b }
  lemma UnknownTU<T, U>(a: T, b: U) ensures !P(a, b) {}  // error
  lemma UseTU() ensures false { UnknownTU<int, int>(2, 1); assert P<int, int>(2, 1); }

  ghost predicate Q<T>(a: int, b: T) { a decreases to b }
  lemma UnknownIntT<T>(a: int, b: T) ensures !Q(a, b) {}  // error
  lemma UseIntT() ensures false { UnknownIntT<int>(2, 1); assert Q<int>(2, 1); }

  ghost predicate R<T>(a: T, b: int) { a nonincreases to b }
  lemma UnknownTInt<T>(a: T, b: int) ensures !R(a, b) {}  // error
  lemma UseTInt() ensures false { UnknownTInt<int>(2, 1); assert R<int>(2, 1); }

  // The types can also differ, and then even equal values need not be comparable.
  lemma UnknownEqual<T, U>(a: T, b: U) ensures a nonincreases to b {}  // error
}

module Components {
  // The first component does not decide the comparison, and the rest of the tuple still counts.
  ghost predicate P<T>(a: T, b: T) { (a, 1 decreases to b, 2) }
  lemma UnknownFirst<T>(a: T, b: T) ensures !P(a, b) {}  // error
  lemma UseFirst() ensures false { UnknownFirst<int>(2, 1); assert P<int>(2, 1); }

  ghost predicate Q<T>(x: int, a: T, b: T) { (x, a decreases to x, b) }
  lemma UnknownLater<T>(x: int, a: T, b: T) ensures !Q(x, a, b) {}  // error
  lemma UseLater() ensures false { UnknownLater<int>(0, 2, 1); assert Q<int>(0, 2, 1); }

  ghost predicate R<T, U>(a: T, b: U) { (a, 1 nonincreases to b, 0) }
  lemma UnknownPair<T, U>(a: T, b: U) ensures !R(a, b) {}  // error
  lemma UsePair() ensures false { UnknownPair<int, int>(1, 1); assert R<int, int>(1, 1); }

  // Values that hold a value of the unknown type.
  lemma UnknownTuple<T>(a: (T, int), b: (T, int)) ensures !(a decreases to b) {}  // error
  lemma UnknownSequence<T>(a: seq<T>, b: T) ensures !(a decreases to b) {}  // error
}

module Members {
  trait Tr<X(00)> {
    ghost const u: X
    ghost predicate Below(b: X) { u decreases to b }
    lemma UnknownBelow(b: X) ensures !Below(b) {}  // error
  }
  class C extends Tr<int> {
    constructor() ensures u == 2 { u := 2; }
  }
  method Use() ensures false {
    var c := new C();
    c.UnknownBelow(1);
    assert c.Below(1);
  }

  class G<X(==)> {
    var x: X
    constructor(x: X) { this.x := x; }
    lemma UnknownField(b: X) ensures !(x decreases to b) {}  // error
  }
}

abstract module Abstract {
  type A
  ghost predicate P(a: A, b: A) { a decreases to b }
  lemma UnknownA(a: A, b: A) ensures !P(a, b) {}  // error
}

module Refined refines Abstract {
  type A = int
  lemma Use() ensures false { UnknownA(2, 1); assert P(2, 1); }
}

module Exporter {
  export Opaque provides T
  type T = int
}

module Middle {
  import opened Exporter`Opaque
  lemma UnknownT(a: T, b: T) ensures !(a decreases to b) {}  // error
}

module ControlsOfTheTest {
  // The facts above are not vacuous: with known types, the same proofs fail or succeed by the order of the type.
  lemma Wrong() ensures !(2 decreases to 1) {}  // error
  lemma WrongIncrease(a: int, b: int) requires a < b ensures a nonincreases to b {}  // error
  lemma NotFalse<T>(a: T, b: T) requires a decreases to b ensures false {}  // error
}
