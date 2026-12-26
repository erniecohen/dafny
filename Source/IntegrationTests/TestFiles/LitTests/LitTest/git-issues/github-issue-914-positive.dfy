// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings

// See github-issue-914.dfy. Uses of two-state functions as values that are still accepted.

class C { var x: int }

twostate predicate P(c: C) { true }
method OldObject(c: C) {
  var d := new C;
  ghost var h := P;
  ghost var b := h(c);
  ghost var partial_: C --> bool := P;
  assert partial_.requires(c) && partial_(c);
}

// If every parameter is `new`, or has a type without references, the value is total.
twostate predicate New(new c: C) { true }
twostate predicate Int(i: int, s: seq<bool>) { i > 0 }
twostate predicate Value<T(!new)>(t: T) { true }
twostate predicate PartialArrow(f: int -> int) { true }
twostate function None(): int { 3 }
method Total() {
  var c := new C;
  ghost var n: C -> bool := New;
  ghost var i: (int, seq<bool>) -> bool := Int;
  ghost var v: int -> bool := Value<int>;
  ghost var a: (int -> int) -> bool := PartialArrow;
  ghost var z: () -> int := None;
  assert n(c) && i(1, []) && v(2) && a(x => x) && z() == 3;
}

// The precondition always holds for the actual type argument.
twostate predicate Any<T>(t: T) { true }
twostate lemma Instance() {
  ghost var h := Any<int>;
  assert h(3);
}

ghost predicate Holds(h: C --> bool, c: C) { h.requires(c) && h(c) }
method Argument(c: C) { var d := new C; ghost var b := Holds(P, c); assert P.requires(c); assert b; }

twostate lemma InLemma(c: C, new d: C) {
  ghost var h := P;
  assert h(c);
  assert allocated(d);
  assert old(allocated(d)) ==> P(d);
}

// A direct call was always checked.
twostate function Calls(c: C): bool { P(c) }
