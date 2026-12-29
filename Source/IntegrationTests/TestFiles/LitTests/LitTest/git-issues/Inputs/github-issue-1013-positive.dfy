// Programs that verify with the trait value in place of "this" (issue 1013): a type test holds for the newtype that it
// names, and its negation is known for any other newtype.  The vacuity controls are the N in github-issue-1013-uses.dfy.
module Uses {
  trait Tr {
    predicate IsQ() { this is Q }
    least predicate Least(n: nat) { this is Q && (n == 0 || Least(n - 1)) }
    greatest predicate Greatest(n: nat) { this is Q && Greatest(n + 1) }
    function Let(): bool { var t := this; t is Q }
    function Pass(): bool { G(this) }
    function Lambda(): bool { (() => this is Q)() }
    function Match(): int { match (this, 1) case (t, _) => if t is Q then 1 else 2 }
    function Cast(): int requires this is Q { (this as Q) as int }
    opaque function Opaque(): bool { this is Q }
    ghost function Equal(t: Tr): bool { this == t && t is Q }
    ghost function InSet(): bool { this in (set t: Tr | t == this && t is Q) }
    const c: bool := this is Q
    function D(b: bool := this is Q): bool { b }
    function B(): bool { this is Q } by method { return this is Q; }
    twostate predicate Two() requires this is Q { true }
    method M() requires this is Q {}
    lemma OnlyQ(n: nat) requires this is Q {}
    lemma Which() ensures !(this is Q) ==> !IsQ() {}
    lemma R() returns (b: bool) ensures b == (this is Q) { b := this is Q; }
  }
  function G(t: Tr): bool { t is Q }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50

  // Of a Q
  lemma PIsQ(q: Q) { assert q.IsQ(); }
  lemma PConverted(qq: QQ) { var q := qq as Q; assert q.IsQ(); }
  lemma PLeast(q: Q) { assert q.Least(0); }
  lemma PBodies(q: Q) { assert q.Let(); assert q.Pass(); assert q.Lambda(); assert q.Match() == 1; }
  lemma PMore(q: Q) { assert q.Equal(q); assert q.InSet(); assert q.c; assert q.D(); assert q.B(); }
  lemma POpaque(q: Q) { reveal q.Opaque(); assert q.Opaque(); }
  method PCalls(q: Q) { var i := q.Cast(); assert i == q as int; ghost var t := q.Two(); q.M(); }
  lemma PForall() { forall q: Q { q.OnlyQ(1); } }
  ghost function PStmt(q: Q): int { q.OnlyQ(1); 5 }
  ghost function PBinding(q: Q): int { var b := q.R(); assert b; 1 }

  // Of a QQ
  lemma PNotIsQ(q: QQ) { assert !q.IsQ(); }
  lemma PNotLeast(q: QQ) { assert !q.Least(0); }
  lemma PNotGreatest(q: QQ) { assert !q.Greatest(0); }
  lemma PNotBodies(q: QQ) { assert !q.Let(); assert !q.Pass(); assert !q.Lambda(); assert q.Match() == 2; }
  lemma PNotMore(q: QQ) { assert !q.Equal(q); assert !q.InSet(); assert !q.c; assert !q.D(); assert !q.B(); }
  lemma PNotOpaque(q: QQ) { reveal q.Opaque(); assert !q.Opaque(); }
  lemma PNotForall(q: QQ) { forall r: QQ { r.Which(); } assert !q.IsQ(); }
  ghost function PNotBinding(q: QQ): int { var b := q.R(); assert !b; 1 }
}

module Contracts {
  class O { var f: int }
  trait Tr {
    predicate IsQQ() { this is QQ }
    lemma M() ensures IsQQ() || this is Q
    function F(o: O): int reads if this is Q then {} else {o} { 0 }
    method W(o: O) modifies if this is Q then {} else {o} {}
    function {:autoReq} H(): int { G() }
    function G(): int requires this is Q { 1 }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 { lemma M() {} }
  newtype QQ extends Tr = x: int | 0 <= x < 50 { lemma M() {} }
  function PF(q: Q, o: O): int { q.F(o) }
  method PW(q: Q, o: O) { q.W(o); }
  function {:autoReq} K(q: Q): int { q.G() }
  method PK(q: Q) { var x := K(q); var y := q.H(); }
}

// "this" as a component of a decreases clause is compared with the value of the newtype.  In any other place, it is
// the trait value.
module Decreases {
  trait Tr {
    lemma T(n: nat) decreases this, n
    lemma U(n: nat) decreases if this is Q then 1 else 0, n
    {
      if n > 0 && this is QQ { PU(this as QQ, n - 1); }
    }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma T(n: nat) decreases this, n {}
  }
  newtype QQ extends Tr = x: int | 0 <= x < 50 {
    lemma T(n: nat) decreases this, n { if n > 0 { PT(this, n - 1); } }
  }
  lemma PT(q: QQ, n: nat) decreases q, n { if n > 0 { q.T(n - 1); } }
  lemma PU(q: QQ, n: nat) decreases 0, n { if n > 0 { q.U(n - 1); } }
}

// These newtypes do not extend the trait, and inherit its members from their base type.
module FromBase {
  trait Tr {
    predicate D() { this is Q }
    predicate B(b: bool := this is Q) { b }
    function F(): int requires this is Q { 1 }
  }
  newtype Q extends Tr = x: int | 0 <= x < 100
  newtype QQ extends Tr = q: Q | q < 50
  newtype OfQ = q: Q | q < 10
  newtype OfQQ = q: QQ | q < 10
  lemma P(s: OfQ, r: OfQQ) { assert s.D() && s.B() && s.F() == 1 && !r.D() && !r.B(); }
}
