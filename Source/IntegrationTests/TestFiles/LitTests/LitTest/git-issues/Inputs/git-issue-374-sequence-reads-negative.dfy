include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidFrame(cs: seq<Cell>, n: int) {
  var f: () ~> int := () requires false reads [cs[n]] => 0;
}
lemma InvalidRange(c: Cell) {
  var f := () requires Step(c.x) > 0 reads [c] => c.x;
}
lemma InvalidBody(c: Cell) {
  var f := () reads [c] => Step(c.x);
}
lemma MissingFrame(c: Cell, d: Cell) {
  var f := () reads [c] => d.x;
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires false reads [c] => 0;
  var g: () ~> int := () requires false reads [d] => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentPre(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads [c] => c.x;
  var g: () ~> int := () requires c.x >= 0 reads [c] => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResult(c: Cell) {
  var f: () ~> int := () reads [c] => c.x;
  var g: () ~> int := () reads [c] => c.x + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var snapshot := c.x;
  var f: () ~> int := () reads [c] => c.x;
  var g: () ~> int := () reads [c] => snapshot;
  assert H.Arity0.Pointwise(f, g);
}
lemma InvalidResult(c: Cell) requires c.x >= 0 {
  var f: () ~> nat := () reads [c] => c.x;
}
lemma SingletonVacuity(c: Cell) requires c.x > 0 {
  var f: () ~> int := () requires c.x > 0 reads [c] => c.x;
  var g: () ~> int := () requires 0 < c.x reads {c} => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x;
  assert false;
}
lemma FormalVacuity(c: Cell) {
  var f: seq<Cell> ~> int := (cs: seq<Cell>) requires |cs| > 0 reads cs => cs[0].x;
  var g: seq<Cell> ~> int := (cs: seq<Cell>) requires 0 < |cs| reads cs + [] => 0 + cs[0].x;
  H.Arity1.Extensionality<seq<Cell>, int>(f, g);
  assert f == g && f([c]) == g([c]);
  assert false;
}
