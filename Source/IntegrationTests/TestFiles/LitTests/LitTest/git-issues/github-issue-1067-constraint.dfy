// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Item 5 of https://github.com/erniecohen/dafny/issues/1067: the constraint of a type based on a number, bool or
// bitvector may call a function. With --additional-axioms, a variable of the type lets the verifier unfold that function,
// not just know that it holds. Lines marked "error" fail with and without the option; lines marked "option" fail only
// without it. The type itself is still checked.

newtype int32 = x | -0x8000_0000 <= x < 0x8000_0000

predicate AtLeast81(x: int32) { 81 <= x }
type Bits = x: int32 | AtLeast81(x) witness *

predicate InRange(x: int32) { 81 <= x <= 4096 }
type BitsToGenerate = x: int32 | InRange(x) witness *

datatype Key = Key(lengthBits: Bits)

method Parameter(b: Bits) {
  assert 81 <= b; // option
}

method SubsetToSubset(b: BitsToGenerate) returns (k: Key) {
  k := Key(lengthBits := b); // option
}

predicate Positive(x: int) { 0 < x }
type Pos = x: int | Positive(x) witness *

method IntBased(p: Pos, q: Pos) returns (r: nat) {
  r := p + q; // option
}

predicate NonNegative(x: int32) { 0 <= x }
type NonNegLong = x: int32 | NonNegative(x) witness *

function Diff(now: NonNegLong, created: NonNegLong): int32 {
  now - created // option: no overflow, since both are non-negative
}

method Local() {
  var b: Bits :| true;
  assert 81 <= b; // option
}

method StillChecked(b: Bits) {
  assert 82 <= b; // error: b may be 81
}

method Vacuity(b: Bits) {
  assert AtLeast81(b);
  assert false; // error
}

// Functions with a precondition: only the calls that the constraint evaluates are permitted.

predicate Even(x: int) requires 0 < x { x % 2 == 0 }
type EvenIfPositive = x: int | 0 < x ==> Even(x)

method Partial(a: EvenIfPositive) {
  assert 0 < a ==> a % 2 == 0; // option
  if a <= 0 {
    assert false; // error
  }
}

method PartialVacuity(a: EvenIfPositive) {
  if 0 < a {
    assert Even(a);
    assert false; // error
  }
}

method Precondition(a: EvenIfPositive) {
  var e := Even(a); // error: a may be negative
}

// A constraint that is not well-formed is reported at the declaration, and its type proves nothing by itself.

type IllFormed = x: int | Even(x) witness 2 // error: precondition

method FromIllFormed(a: IllFormed) {
  assert false; // error
}

// Type parameters, bool and bitvectors.

ghost predicate Five<A(!new)>(x: int) { x == 5 && exists a: A :: true }
type G<A(!new)> = x: int | Five<A>(x) witness *

method Generic<A(!new)>(g: G<A>, h: G<bool>) {
  assert g == 5 && h == 5; // option
}

method GenericVacuity<A(!new)>(g: G<A>, h: G<bool>) {
  assert Five<A>(g) && Five<bool>(h);
  assert false; // error
}

predicate Holds(b: bool) { b }
type True = b: bool | Holds(b) witness true
predicate Small(b: bv8) { b < 10 }
type SmallBits = b: bv8 | Small(b)

method Others(t: True, s: SmallBits) {
  assert t; // option
  assert s < 10; // option
}

method OthersVacuity(t: True, s: SmallBits) {
  assert Holds(t) && Small(s);
  assert false; // error
}

// Visibility: an opaque function, or one whose body is not exported, stays closed.

opaque predicate Closed(x: int) { 81 <= x }
type FromClosed = x: int | Closed(x) witness *

method Opaque(c: FromClosed) {
  assert 81 <= c; // error: Closed is opaque
}

method Revealed(c: FromClosed) {
  reveal Closed();
  assert 81 <= c; // option
}

module Exporter {
  export provides P reveals T
  predicate P(x: int) { 81 <= x }
  type T = x: int | P(x) witness 81
}

module Client {
  import Exporter
  method Hidden(t: Exporter.T) {
    assert Exporter.P(t);
    assert 81 <= t; // error: the body of P is not exported
  }
}

abstract module Unspecified {
  predicate P(x: int)
  type T = x: int | P(x) witness *
  method M(t: T) {
    assert P(t);
    assert false; // error
  }
}

module Specified refines Unspecified {
  predicate P(x: int) { x == 4 }
  method Four(t: T) {
    assert t == 4; // option
  }
}

// Only the compiled part of the predicate mentions the type, so there is no circular dependency; the assumption about
// "t" does not help to prove that "x" is a "Three".

predicate IsThree(x: int) {
  x == 3
} by method {
  var t: Three := x; // error
  return x == t;
}
type Three = x: int | IsThree(x) witness 3
