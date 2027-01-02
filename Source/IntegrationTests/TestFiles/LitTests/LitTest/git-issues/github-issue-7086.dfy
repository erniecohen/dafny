// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The local variables of a statement in "old" are values of the current state, which need not be allocated in the old one

class C { var f: int }
datatype D = D(x: C)

method Pattern(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { var (y, z) := (c, 0); } d.f); // error
}

method Match(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { match D(c) { case D(y) => } } d.f); // error
}

twostate lemma Arbitrary(d: C, new c: C) {
  var b := old(assert allocated(c) by { var y: C? := *; assume {:axiom} y == c; } d.f); // error
}

twostate lemma OldMatch(d: C, new c: C) {
  var b := old(assert allocated(c) by { match D(c) { case D(y) => } } d.f); // error
}

twostate lemma OldPattern(d: C, new c: C) {
  var b := old(assert allocated(c) by { var (y, z) := (c, 0); } d.f); // error
}

method SuchThat(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { var y: C :| y == c; } d.f); // error: y ranges over what is allocated at L
}

method Valid(d: C) {
  label L:
  ghost var b := old@L(assert true by { var (y, z) := (d, 0); assert allocated(y); } d.f);
  ghost var e := old@L(assert true by { var y: C :| y == d; assert allocated(y); } d.f);
  ghost var g := old@L(assert true by { if y: C :| y == d { assert allocated(y); } } d.f);
}
