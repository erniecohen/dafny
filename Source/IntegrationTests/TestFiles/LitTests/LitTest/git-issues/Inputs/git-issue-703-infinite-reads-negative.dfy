include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidBody(S: iset<Cell>, c: Cell) {
  var f := () reads S => Step(c.x);
}
lemma MissingFrame(S: iset<Cell>, c: Cell) {
  var f := () reads S => c.x;
}
lemma IsetVersusEmpty(c: Cell) {
  var f: () ~> int := () reads iset{c} => 0;
  var g: () ~> int := () reads {} => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentIsets(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires c.x > 0 reads iset{c, d} => 0;
  var g: () ~> int := () requires 0 < c.x reads {c} => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentPre(S: iset<Cell>, c: Cell) requires c in S {
  var f: () ~> int := () requires c.x > 0 reads S => c.x;
  var g: () ~> int := () requires c.x >= 0 reads S => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentFunctions(h: bool -> set<Cell>, k: bool -> set<Cell>) requires h(true) != k(true) {
  var f: () ~> int := () reads h => 0;
  var g: () ~> int := () reads k => 0;
  assert H.Arity0.Pointwise(f, g);
}
// The documented boundary: at an unallocated, possibly infinite iset argument
// the two footprints are unrelated finite views.
lemma FormalBoundary() {
  var f: iset<Cell> ~> int := (S: iset<Cell>) reads S => 0;
  var g: iset<Cell> ~> int := (S: iset<Cell>) reads S * S => 0;
  assert H.Arity1.Pointwise<iset<Cell>, int>(f, g);
}
// Heap-reading function frames stay rejected inside lambdas.
lemma HeapReadingFrame(g: int ~> int) requires forall i :: g.requires(i) {
  var f := () reads g.reads => 0;
}
lemma IsetVacuity(c: Cell) requires c.x > 0 {
  ghost var S: iset<Cell> := iset{c};
  var f: () ~> int := () requires c.x > 0 reads S => c.x;
  var g: () ~> int := () requires 0 < c.x reads {c} => c.x;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x;
  assert false;
}
lemma FunctionVacuity(h: bool -> set<Cell>, c: Cell) requires c in h(true) {
  var f: () ~> int := () requires c.x > 0 reads h => c.x;
  var g: () ~> int := () requires 0 < c.x reads h => c.x;
  assert H.Arity0.Pointwise(f, g);
  if c.x > 0 {
    assert c in f.reads();
  }
  assert false;
}
method MembershipVacuity(c: Cell) modifies c {
  label Before:
  ghost var S: iset<Cell> := iset{c};
  var f: () ~> int := () reads S => 0;
  c.x := 1;
  var d := new Cell;
  assert c in old@Before(f.reads()) && c in f.reads() && d !in f.reads();
  assert false;
}
