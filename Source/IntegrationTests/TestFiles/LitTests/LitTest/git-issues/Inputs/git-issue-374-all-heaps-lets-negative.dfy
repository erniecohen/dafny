include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidRhs(c: Cell) {
  var f := () reads c => (var n := Step(c.x); n);
}
lemma InvalidBody(c: Cell) {
  var f := () reads c => (var n := c.x; Step(n));
}
lemma InvalidRange(c: Cell) {
  var f := () requires (var n := Step(c.x); n > 0) reads c => c.x;
}
lemma InvalidBinding(c: Cell) requires c.x >= 0 {
  // The formation heap's nonnegativity cannot justify the binding in every heap.
  var f: () ~> int := () reads c => (var n: nat := c.x; n);
}
lemma InvalidFrame(cs: seq<Cell>, i: int) {
  var f := () requires false reads (var c := cs[i]; c) => 0;
}
lemma MissingReads(c: Cell, d: Cell) {
  var f := () reads c => (var x := d.x; x);
}
lemma DifferentPre(c: Cell) {
  var f: () ~> int := () requires (var n := c.x; n > 0) reads c => c.x;
  var g: () ~> int := () requires c.x >= 0 reads c => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires false reads (var x := c; x) => 0;
  var g: () ~> int := () requires false reads d => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResult(c: Cell) {
  var f: () ~> int := () reads c => (var n := c.x; n);
  var g: () ~> int := () reads c => c.x + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var before := c.x;
  var f: () ~> int := () reads c => (var n := c.x; n);
  var g: () ~> int := () reads c => before;
  assert H.Arity0.Pointwise(f, g);
}
lemma Vacuity(c: Cell) requires c.x > 0 {
  var f: () ~> int := () requires c.x > 0 reads c => (var n := c.x; Step(n));
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x + 1;
  assert false;
}
lemma FormalVacuity(c: Cell) {
  var f: int ~> int := (i: int) reads c => (var n := c.x; n + i);
  var g: int ~> int := (i: int) reads c => c.x + i;
  H.Arity1.Extensionality<int, int>(f, g);
  assert f == g && f(2) == g(2);
  assert false;
}
