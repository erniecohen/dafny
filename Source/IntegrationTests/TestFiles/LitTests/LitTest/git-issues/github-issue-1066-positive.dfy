// RUN: %verify "%s" > "%t"
// RUN: %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --legacy-wildcard-reads "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Positive controls for github-issue-1066.dfy: what the frame axiom of a function with "reads *" still proves.

class C {
  var v: int
  constructor () { }
  function M(): int reads * { if v == 101 then 1 else 2 }
}
function F(c: C): int reads * { if c.v == 101 then 1 else 2 }
function {:axiom} Unknown(c: C, s: seq<C>): int reads *
twostate function {:axiom} UnknownTwo(c: C, new d: C): int reads *

// Allocation alone preserves the value: every object that was allocated is unchanged.
method Allocation(c: C, s: seq<C>) {
  ghost var a := Unknown(c, s);
  ghost var m := c.M();
  var d := new C();
  assert Unknown(c, s) == a;
  assert c.M() == m;
}
// The same for an object that the method allocated itself.
method AllocationLater() {
  var c := new C();
  ghost var a := Unknown(c, [c]);
  var d := new C();
  assert Unknown(c, [c]) == a;
}
method AllocationTwoState(c: C) {
  label L:
  var d := new C();
  ghost var a := UnknownTwo@L(c, d);
  var e := new C();
  assert UnknownTwo@L(c, d) == a;
}
// The previous heap may be the current one.
method AllocationTwoStateSameHeap(c: C) {
  ghost var a := UnknownTwo(c, c);
  var d := new C();
  assert UnknownTwo(c, c) == a;
}
// The value follows the state.
method Changes() {
  var c := new C();
  c.v := 101; var a := F(c); assert a == 1;
  c.v := 5; var b := F(c); assert b == 2;
}
// Function values.
method Values(c: C) modifies c {
  var f: C ~> int := F;
  c.v := 101; var a := f(c); assert a == 1;
  c.v := 5; var b := f(c); assert b == 2;
  var g := () reads * => c.v;
  assert g.requires();
  c.v := 7;
  assert g() == 7;
}
// The members of the reads set are allocated.
method ReadsAreAllocated(c: C) {
  ghost var f: C ~> int := F;
  ghost var g := () reads * => c.v;
  assert f.requires(c) && g.requires();
  assert forall o <- f.reads(c) :: allocated(o);
  assert forall o <- g.reads() :: allocated(o);
}
function Apply(f: C ~> int, c: C): int requires f.requires(c) reads f.reads(c) { f(c) }
function Caller(c: C): int reads * { Apply(F, c) + Apply((x: C) reads * => x.v, c) }
