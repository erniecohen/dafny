// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-option:O:smt.relevancy=0 "%s" >> "%t"
// RUN: %verify --legacy-old-state-domains "%s" >> "%t"
// RUN: %verify "%S/Inputs/github-issue-816-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/815, 816 and 817): inside `old`, a bound variable ranges
// over the objects that are allocated in the old state.  Each assertion below that is marked as an error is
// false, and each verified.
// - 816: a bound such as `o in s` or `o == d` was taken to imply that `o` is allocated.  In the old state it does
//   not, when s or d is newer.  So the comprehension had objects that its well-formedness check ignores.
// - 817: the witness of a let-such-that expression did not have to be allocated in the old state.
// - 815: the induction hypothesis of a quantifier did not say that its objects are allocated in the old state.
// The hidden --legacy-old-state-domains restores this: with it, everything here verifies.  The uses that have to
// keep verifying are in Inputs/github-issue-816-positive.dfy.
// (`if c.f == c.f` only avoids the warning that a use of `old` has no effect.)

class C { var f: int constructor() { f := 0; } }
function Id(o: C): C { o }
function K(o: C): int requires false ensures false { 0 }
function Z(n: nat): nat { if n == 0 then 0 else Z(n - 1) }  // Z(n) == 0 for all n

// ---- 816

method SetComprehension(c: C) {
  var d := new C();
  ghost var S := old(if c.f == c.f then (set o: C | o == d && Id(o) == d) else {});
  ghost var T := old(if c.f == c.f then (set o: C | Id(o) == d) else {});  // S == T, since Id is the identity
  assert T == {};
  assert S != T by { assert d in S; }  // error
}

method CollectionBound(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var S := old(if c.f == c.f then (set o: C | o in s) else {});
  assert c in S;
  assert d in S;  // error
}

method SetWithTerm(c: C) {
  var d := new C();
  ghost var s := {d};
  ghost var S := old(if c.f == c.f then (set o: C | o in s :: 1) else {});
  assert 1 in S by { assert d in s; }  // error
}

method MapComprehension(c: C) {
  var d := new C();
  ghost var m := old(if c.f == c.f then (map o: C | o == d && Id(o) == d :: 0) else map[]);
  assert d in m.Keys;  // error
}

method GeneralMapComprehension(c: C) {
  var d := new C();
  ghost var s := {d};
  ghost var m := old(if c.f == c.f then (map o: C | o in s :: Id(o) := 0) else map[]);
  assert Id(d) in m.Keys;  // error
}

method Quantifier(c: C) {
  var d := new C();
  ghost var s := {d};
  ghost var b := old(c.f == c.f && exists o: C :: o in s);
  assert b by { assert d in s; }  // error
}

method AtLabel(c: C) {
  label L:
  var d := new C();
  ghost var s := {c, d};
  ghost var S := old@L(if c.f == c.f then (set o: C | o in s) else {});
  assert d in S;  // error
}

twostate function InFunction(c: C, new d: C): set<C> reads c {
  old(if c.f == c.f then (set o: C {:nowarn} | o == d) else {})
}

method TwoStateFunction(c: C) {
  var d := new C();
  assert d in InFunction(c, d);  // error
}

twostate predicate WellFormed(c: C, new d: C)
  requires fresh(d)
  ensures d in old(if c.f == c.f then (set o: C {:nowarn} | o == d) else {})  // error
{
  true
}

// The call facts of the body were assumed for `d` too, although the body is not checked for it.  The solver
// may ignore such a fact, since `d` is not in the domain either, but not with smt.relevancy=0.
method CallsInQuantifier(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var b := old(c.f == c.f && forall o: C | o in s :: (if o == d then K(o) else 0) == 0);
  assert d in s;
  assert false;  // error
}

method CallsInMap(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var m := old(if c.f == c.f then (map o: C | o in s :: (if o == d then K(o) else 0)) else map[]);
  assert d in s;
  assert d !in m;
  assert false;  // error
}

// ---- 817

method Witness(c: C) {
  var d := new C();
  ghost var g := old(c.f + (var o: C :| o == d; 0));  // error
  assert false;
}

method WitnessAtLabel(c: C) {
  label L:
  var d := new C();
  ghost var g := old@L(c.f + (var o: C, i: int :| o == d && i == 3; i));  // error
  assert false;
}

// The condition of a let-such-that expression has comprehensions of its own.  They follow the same rule.
method Condition(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var S := old(if c.f == c.f then var R: set<C> :| R == (set o: C | o in s); R else {});
  assert d in S;  // error
}

method NestedCondition(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var S := old(if c.f == c.f then
    var R: set<C> :| R == (var Q: set<C> :| Q == (set o: C | o in s); Q); R else {});
  assert d in S;  // error
}

method OldInCondition(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var S := var R: set<C> :| R == old(if c.f == c.f then (set o: C | o in s) else {}); R;
  assert d in S;  // error
}

// ---- 815

method Induction(c: C) {
  var d := new C();
  assert old(c.f == c.f &&
    forall n: nat, o: C {:induction n, o} {:nowarn} :: (o != d || n < 0) && (Z(n) != 0 || n == 0));  // error
  assert Z(1) != 0;
}
