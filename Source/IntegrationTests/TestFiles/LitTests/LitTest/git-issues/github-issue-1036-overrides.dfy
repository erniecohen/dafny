// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1036: the contract of a trait member is checked against that of the member
// that overrides it, for the "this" of the override, which is not a trait value. So "this as C" for a datatype, and
// "this as D" for a class, became ill-typed Boogie expressions, and Dafny crashed.

module Reads {
  trait T { function R(): int reads if this is C then {this as C} else {} }
  class C extends T { function R(): int reads this { 0 } }
  datatype D extends T = D { function R(): int { 0 } }  // error: R needs a decreases clause
}

module ReadsWithDecreases {
  trait T { function R(): int reads if this is C then {this as C} else {} decreases 0 }
  class C extends T { function R(): int reads this decreases 0 { 0 } }
  datatype D extends T = D { function R(): int decreases 0 { 0 } }
  datatype E extends T = E(d: D) { function R(): int decreases 0 { 0 } }
}

module OtherDatatype {
  trait T { function R(): int ensures this is E ==> (this as E).n == (this as E).n }
  class C extends T { function R(): int { 0 } }
  datatype D extends T = D { function R(): int { 0 } }
  datatype E extends T = E(n: int) { function R(): int { 0 } }
}

module Ensures {
  trait T { function R(): int ensures this is C ==> (this as C) == (this as C) ensures this is D ==> R() == 0 }
  class C extends T { function R(): int ensures R() == 0 { 0 } }
  datatype D extends T = D { function R(): int ensures R() == 0 { 0 } }
}

module Requires {
  trait T { function R(): int requires this is C ==> (this as C).k == 0 requires this is D ==> (this as D).n == 0 }
  class C extends T { const k: int  function R(): int requires k == 0 { 1 } }
  datatype D extends T = D(n: int) { function R(): int requires n == 0 { 0 } }
}

module Decreases {
  trait T { function R(): int decreases if this is C then {this as C} else {} }
  class C extends T { function R(): int decreases {this} { 1 } }
  datatype D extends T = D { function R(): int decreases var none: set<object> := {}; none { 0 } }
}

module TypeParameters {
  trait T<Y> { function R(): int reads if this is C<Y> then {this as C<Y>} else {} ensures this is D<Y> ==> R() == 0 decreases 0 }
  class C<Z> extends T<Z> { function R(): int reads this ensures R() == 0 decreases 0 { 0 } }
  datatype D<X> extends T<X> = D(x: X) { function R(): int ensures R() == 0 decreases 0 { 0 } }
}

module MethodsAndTwoStates {
  trait T {
    method M() returns (r: int)
      requires this is C ==> (this as C).f == 0
      modifies if this is C then {this as C} else {}
      ensures this is C ==> (this as C).f == (this as C).f
      ensures this is D ==> r == 1
      decreases if this is C then {this as C} else {}
    twostate predicate Z()
      reads if this is C then {this as C} else {}
      ensures this is C ==> (this as C).f == (this as C).f
      decreases 0
    twostate lemma L()
      requires this is D ==> (this as D).n == 0
      ensures this is C ==> (this as C).f == (this as C).f
  }
  class C extends T {
    var f: int
    method M() returns (r: int) requires f == 0 modifies this ensures r == 1 decreases {this} { r := 1; }
    twostate predicate Z() reads this decreases 0 { true }
    twostate lemma L() { }
  }
  datatype D extends T = D(n: int) {
    method M() returns (r: int) ensures r == 1 decreases var none: set<object> := {}; none { r := 1; }
    twostate predicate Z() decreases 0 { true }
    twostate lemma L() requires n == 0 { }
  }
}

// Overrides that do not meet the contract of the trait: each member of D is an error.
module Wrong {
  trait T {
    function Reads(o: object): int reads if this is C then {this as C} else {} decreases 0
    function Requires(): int requires this is C ==> (this as C).f == 0 requires this is D ==> (this as D).n == 0
    function Ensures(): int ensures this is C ==> (this as C).f == (this as C).f ensures this is D ==> Ensures() == 1
    function Decreases(): int decreases if this is C then {this as C} else {}
    method Modifies(c: C) modifies if this is C then {this as C} else {}
    method Post() returns (r: int) ensures this is C ==> (this as C).f == (this as C).f ensures this is D ==> r == 1
    twostate lemma Two() requires this is C ==> (this as C).f == 0 requires this is D ==> (this as D).n == 0
  }
  class C extends T {
    const f: int
    function Reads(o: object): int decreases 0 { 0 }
    function Requires(): int { 0 }
    function Ensures(): int ensures Ensures() == 1 { 1 }
    function Decreases(): int decreases {this} { 0 }
    method Modifies(c: C) { }
    method Post() returns (r: int) ensures r == 1 { r := 1; }
    twostate lemma Two() { }
  }
  datatype D extends T = D(n: int) {
    function Reads(o: object): int reads o decreases 0 { 0 }
    function Requires(): int requires n == 1 { 0 }
    function Ensures(): int { 0 }
    function Decreases(): int decreases {null as object?} { 0 }
    method Modifies(c: C) modifies c { }
    method Post() returns (r: int) { r := 2; }
    twostate lemma Two() requires n == 1 { }
  }
}

// The contract and the body of a trait member at a call, for a receiver of the datatype.
module Calls {
  trait T {
    predicate Zero() reads if this is C then {this as C} else {} { this is C ==> (this as C).f == 0 }
    ghost function Frame(): set<object> { if this is C then {this as C} else {} }
    method M() requires Zero() modifies Frame() ensures this is C ==> (this as C).f == 0 { }
  }
  class C extends T { var f: int }
  datatype D extends T = D(x: int)
  // The verifier does not know that no D is a C.
  method Use(d: D, c: C) requires c.f == 0 && !(d as T is C) modifies c {
    d.M();
    assert d.Zero() && d.Frame() == {};
    c.M();
    assert c.Zero() && c.Frame() == {c};
  }
  method Precondition(c: C) modifies c { c.M(); }  // error
  method Vacuity(d: D) { d.M(); assert d.Frame() != {}; }  // error
}
