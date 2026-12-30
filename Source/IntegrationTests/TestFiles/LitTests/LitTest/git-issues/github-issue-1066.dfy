// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-wildcard-reads "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1066): every method below except Receiver verified, as it still
// does with --legacy-wildcard-reads.  The frame axiom of a function with "reads *" preserved its value from a state in
// which an argument was not yet allocated, and the reads set of the value of such a function was the set of all
// allocated objects, which grows, although the axioms about function values preserve a reads set as long as its members
// do not change.  Every "ensures false" is an error.

class C {
  var v: int
  var next: C?
  constructor () ensures next == null { next := null; }
  function M(): int reads * { if v == 101 then 1 else 2 }
}

// The argument is newer than the state that the value is compared with.
function F(c: C): int reads * { if c.v == 101 then 1 else 2 }
method Argument() ensures false { // error
  var c := new C();
  c.v := 101; var a := F(c);
  c.v := 5; var b := F(c);
}
// A receiver had to be allocated in the earlier state already.
method Receiver() ensures false { // error
  var c := new C();
  c.v := 101; var a := c.M(); assert a == 1;
  c.v := 5; var b := c.M(); assert b == 2;
}
opaque function Op(c: C): int reads * { if c.v == 101 then 1 else 2 }
method Opaque() ensures false { // error
  reveal Op();
  var c := new C();
  c.v := 101; var a := Op(c);
  c.v := 5; var b := Op(c);
}
trait Tr { function N(c: C): int reads * }
class K extends Tr {
  constructor () { }
  function N(c: C): int reads * { if c.v == 101 then 1 else 2 }
}
method Override(k: K) ensures false { // error
  var c := new C();
  var t: Tr := k;
  c.v := 101; var a := t.N(c); assert a == (t as K).N(c);
  c.v := 5; var b := t.N(c); assert b == (t as K).N(c);
}
least predicate LP(c: C) reads * { c.v == 101 }
method Extreme() ensures false { // error
  var c := new C();
  c.v := 101; ghost var a := LP(c); assert a;
  c.v := 5; ghost var b := LP(c); assert !b;
}
iterator It() yields (y: int) { yield; }
function I(i: It): int reads * { if i.y == 101 then 1 else 2 }
method Iterator() ensures false { // error
  var i := new It();
  i.y := 101; var a := I(i); assert a == 1;
  i.y := 5; var b := I(i); assert b == 2;
}

// Two-state functions.  In OldHeap, the argument is old, but the object that the function reaches through the
// previous state is newer than the state that the value is compared with.
twostate function T(c: C): int reads * { if c.v == 101 then 1 else 2 }
method TwoState() ensures false { // error
  var c := new C();
  label L:
  c.v := 101; ghost var a := T@L(c);
  c.v := 5; ghost var b := T@L(c);
}
twostate function O(c: C): int reads * { var d := old(c.next); if d != null && d.v == 101 then 1 else 2 }
method OldHeap(c: C) requires c.next == null modifies c ensures false { // error
  var d := new C();
  c.next := d;
  label L:
  c.next := null;
  d.v := 101; ghost var a := O@L(c);
  d.v := 5; ghost var b := O@L(c);
}

// Function values.
method Value() ensures false { // error
  var f: C ~> int := F;
  var c := new C();
  c.v := 101; var a := f(c); assert a == 1;
  c.v := 5; var b := f(c); assert b == 2;
}
function Apply(f: C ~> int, c: C): int requires f.requires(c) reads f.reads(c) { f(c) }
method HigherOrder() ensures false { // error
  var c := new C();
  c.v := 101; var a := Apply(F, c); assert a == 1;
  c.v := 5; var b := Apply(F, c); assert b == 2;
}

// The reads set of a function value: by the old definition c and d are in t, and by the frame axiom t is s.
method ReadsOfFunction(c: C) ensures false { // error
  ghost var f: C ~> int := F;
  ghost var s := f.reads(c);
  var d := new C();
  ghost var t := f.reads(c);
  if c in s && d in t { assert d !in s; }
}
method ReadsOfLambda(c: C) ensures false { // error
  ghost var f := () reads * => c.v;
  ghost var s := f.reads();
  var d := new C();
  ghost var t := f.reads();
  if c in s && d in t { assert d !in s; }
}
ghost function ReadsOf(f: C ~> int, c: C): set<object?> requires f.requires(c) reads f.reads(c) { f.reads(c) }
method ReadsThroughFunction(c: C) ensures false { // error
  ghost var s := ReadsOf(F, c);
  var d := new C();
  ghost var t := ReadsOf(F, c);
  if c in s && d in t { assert d !in s; }
}

// Which objects such a reads set contains is not known.
method Member(c: C) {
  ghost var f: C ~> int := F;
  assert f.requires(c);
  assert c in f.reads(c); // error
}
method MemberOfLambda(c: C) {
  ghost var f := () reads * => c.v;
  assert c in f.reads(); // error
}
