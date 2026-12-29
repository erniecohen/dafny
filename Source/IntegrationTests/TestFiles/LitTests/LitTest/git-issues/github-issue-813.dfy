// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --legacy-forall-call-conclusions "%s" >> "%t"
// RUN: %verify "%S/Inputs/github-issue-813-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/813, 814 and 815): what a `forall` statement that
// calls a lemma concludes, and the induction hypothesis of a lemma, which is made in the same way.  Each
// method and lemma below is false, and each verified.
// - 813: `old` in the postcondition of a two-state lemma meant the state before the statement, not the
//   previous state of the call, and so did `old` in an argument of the call.
// - 814: the conclusion also held for objects that are not allocated, for which the call is not checked.
// - 815: so did the induction hypothesis of a two-state lemma, for objects not allocated in its old state.
// The hidden --legacy-forall-call-conclusions restores this: with it, everything here verifies.  The uses that
// have to keep verifying are in Inputs/github-issue-813-positive.dfy.

class C { var f: int constructor() { f := 0; } }
ghost predicate P(i: int) { true }
ghost predicate Q(c: C) { true }
function Z(n: nat): nat { if n == 0 then 0 else Z(n - 1) }  // Z(n) == 0 for all n

// ---- 813: `old` in the postcondition of a two-state lemma

twostate lemma Changed(c: C, i: int)
  requires old(c.f) != c.f
  ensures P(i) && old(c.f) != c.f
{
}

method OldOfMethod(c: C) requires c.f == 0 modifies c {
  c.f := 1;
  forall i | 0 <= i < 3 { Changed(c, i); }
  assert P(1);
  assert false;  // error
}

method OldAtLabel(c: C) modifies c {
  c.f := 0;
  label L:
  c.f := 1;
  forall i | 0 <= i < 3 { Changed@L(c, i); }
  assert P(1);
  assert false;  // error
}

twostate lemma WasOne(c: C, i: int)
  requires old(c.f) == 1
  ensures P(i) && old(c.f) == 1
{
}

method OtherLabel(c: C) requires c.f == 0 modifies c {
  c.f := 1;
  label L:
  c.f := 2;
  forall i | 0 <= i < 3 { WasOne@L(c, i); }
  assert P(1);
  assert old@L(c.f) == 1;
  assert old(c.f) == 1;  // error: this is the old state of the method, not of the call
}

twostate lemma IsNew(new c: C, i: int)
  requires fresh(c)
  ensures P(i) && fresh(c)
{
}

method Fresh() {
  var c := new C();
  forall i | 0 <= i < 3 { IsNew(c, i); }
  assert P(1);
  assert false;  // error
}

twostate lemma NotUnchanged(c: C, i: int)
  requires !unchanged(c)
  ensures P(i) && !unchanged(c)
{
}

method Unchanged(c: C) requires c.f == 0 modifies c {
  c.f := 1;
  forall i | 0 <= i < 3 { NotUnchanged(c, i); }
  assert P(1);
  assert false;  // error
}

twostate predicate Differs(c: C) reads c { old(c.f) != c.f }

twostate lemma CallsDiffers(c: C, i: int)
  requires Differs(c)
  ensures P(i) && Differs(c)
{
}

method TwoStatePredicate(c: C) requires c.f == 0 modifies c {
  c.f := 1;
  forall i | 0 <= i < 3 { CallsDiffers(c, i); }
  assert P(1);
  assert false;  // error
}

class D {
  var f: int
  twostate lemma Receiver(i: int)
    requires old(f) == 0 && f == 1
    ensures P(i) && old(f) == 0 && f == 1
  {
  }
  method M() requires f == 0 modifies this {
    f := 1;
    forall i | 0 <= i < 3 { Receiver(i); }
    assert P(1);
    assert false;  // error
  }
}

// The induction hypothesis had the same fault: without it, the second postcondition fails.
twostate lemma InductionOld(c: C, n: nat)
  requires old(c.f) != c.f
  ensures old(c.f) != c.f
  ensures Z(n) != 0 || n == 0  // error: false for n == 1
{
}

// ---- 813: `old` in an argument of the call

lemma IsZero(a: int, i: int)
  requires a == 0
  ensures P(i) && a == 0
{
}

method OldArgument(c: C) requires c.f == 0 modifies c {
  c.f := 1;
  forall i | 0 <= i < 3 { IsZero(old(c.f), i); }
  assert P(1);
  assert false;  // error
}

// ---- 814: objects that are not allocated

lemma IsAllocated(c: C)
  ensures Q(c) && allocated(c)
{
}

method AllocatedInPostcondition() {
  forall c: C { IsAllocated(c); }
  var d := new C();
  assert Q(d);
  assert false;  // error
}

lemma Given(c: C, a: bool)
  requires a
  ensures Q(c) && a
{
}

method AllocatedInArgument() {
  forall c: C { Given(c, allocated(c)); }
  var d := new C();
  assert Q(d);
  assert false;  // error
}

// ---- 815: the induction hypothesis for an object that is not allocated in the old state

ghost predicate Diff(c: C, d: C, k: nat) decreases k { if k == 0 then c != d else Diff(c, d, k - 1) }

twostate lemma InductionNew(n: nat, c: C, new d: C)
  requires fresh(d)
  ensures Diff(c, d, 0)
  ensures Z(n) != 0 || n == 0  // error: false for n == 1
{
  assert !Diff(d, d, 0);
}
