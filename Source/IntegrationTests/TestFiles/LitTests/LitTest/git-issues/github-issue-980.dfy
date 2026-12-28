// RUN: %exits-with 4 %verify --type-system-refresh --member-invariants --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/980 : a value of a general trait P with invariants satisfies those of its
// own type, since an override called through P relies on them.  So a 'raw P' converts to P only if it is known to be a
// value of a type like D, and not only a 'raw D'.

module Conversions {
  trait P {
    const k: int := 1
    invariant k > 0
    method Div() returns (r: int)
  }
  datatype D extends P = D(x: int, y: int) {
    invariant x > 0
    witness D(1, 1)
    method Div() returns (r: int) { r := 10 / x; }
  }

  // The program of the issue: this divided by zero
  method Main() {
    var d: raw D := D(0, 0);
    var q: raw P := d;
    var p: P := q;                                     // error: D's invariant
    var r := p.Div();
  }

  method Unknown(q: raw P) returns (p: P)
    requires q.k > 0
  {
    p := q;                                            // error: the invariants of the type of q
  }
  method Receiver(q: raw P) returns (r: int)
    requires q.k > 0
  {
    r := q.Div();                                      // error: the same
  }
  method Elements(s: seq<raw P>) returns (t: seq<P>)
    requires forall q <- s :: q.k > 0
  {
    t := s;                                            // error: the same
  }
  method Test(q: raw P)
    requires q.k > 0
  {
    assert q is P;                                     // error: the same
  }

  method Known(d: raw D, q: raw P, e: D, o: P) returns (p: P)
    requires d.x > 0
    requires q is P
  {
    var a: raw P := d;
    p := a;
    p := q;
    var b: raw P := if e.y > 0 then e else o;
    p := b;
    var r := b.Div();
  }
  method KnownElements(s: seq<raw P>, d: raw D) returns (t: seq<P>)
    requires forall i | 0 <= i < |s| :: s[i] is P
    requires d.x > 0
  {
    t := s;
    var u: seq<raw P> := [d];
    t := u;
  }
  lemma OwnInvariants(p: P)
    requires p is raw D
    ensures p is D && (p as D).x > 0
  {
  }
  lemma Vacuity(p: P, d: D, q: raw P)
    ensures false                                      // error
  {
  }
  lemma VacuityOfTest(q: raw P)
    requires q is raw D && !(q is P)
    ensures false                                      // error
  {
  }
}

module Generic {
  trait P<X> {
    const k: int
    invariant k > 0
    function Get(): int
  }
  trait Q<X> extends P<X> {
    const j: int
    invariant j > k
  }
  datatype D<X> extends Q<X> = D(x: X) {
    invariant j > k + 2
    function Get(): int ensures Get() > 2 { j - k }
  }
  method Convert<X>(d: D<X>, q: Q<X>) returns (p: P<X>, r: P<X>) {
    p := d;
    r := q;
  }
  method FromRaw<X>(d: raw D<X>) returns (p: P<X>)
    requires d.k > 0 && d.j > d.k + 2
  {
    var q: raw P<X> := d;
    p := q;
  }
  method FromRawBad<X>(d: raw D<X>) returns (p: P<X>)
    requires d.k > 0 && d.j > d.k
  {
    var q: raw P<X> := d;
    p := q;                                            // error: D's invariant
  }
  method ToParent(q: raw Q<int>) returns (p: P<int>)
    requires q is Q<int>
  {
    var r: raw P<int> := q;
    p := r;
  }
  lemma Vacuity<X>(d: D<X>, q: Q<X>, p: P<X>)
    ensures false                                      // error
  {
  }
}

module Classes {
  trait P {
    const k: int
    invariant k > 0
  }
  class C extends P {
    const n: int
    invariant n > k
    constructor() { k := 1; n := 2; }
  }
  method Convert(c: C) returns (p: P) {
    p := c;
    var q: raw P := c;
    p := q;
    p := new C();
  }
  method Bad(c: raw C) returns (p: P)
    requires c.k > 0
  {
    var q: raw P := c;
    p := q;                                            // error: C's invariant
  }
}

// An invariant that a refining module adds is checked for an inherited conversion, too
module Base {
  trait P {
    const k: int := 1
    invariant k > 0
  }
  datatype D extends P = D(x: int)
  method Convert() returns (p: P) {
    var d: raw D := D(0);
    var q: raw P := d;
    p := q;                                            // error, in Refining only
  }
}
module Refining refines Base {
  datatype D ... {
    invariant x > 0
  }
}
