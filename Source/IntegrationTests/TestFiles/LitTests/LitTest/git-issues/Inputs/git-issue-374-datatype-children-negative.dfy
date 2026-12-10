include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
datatype Box<T> = Box(value: T)
datatype Choice = Empty | Value(value: int)
datatype Positive = Positive(value: nat)
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidArgument(c: Cell) {
  var f := () reads c => Box(Step(c.x));
}
lemma InvalidSubset(c: Cell) {
  var f := () reads c => Positive(c.x);
}
lemma FormationSubset(c: Cell) requires c.x >= 0 {
  var f := () reads c => Positive(c.x);
}
lemma InvalidDestructor(c: Cell, p: Choice) {
  var f := () reads c => c.x + p.value;
}
lemma InvalidRange(c: Cell, p: Choice) {
  var f := () requires p.value > 0 reads c => c.x;
}
lemma InvalidFrame(c: Cell, p: Choice) {
  var f := () requires p.Value? reads Box(if p.value > 0 then c else c).value => 0;
}
lemma MissingReads(c: Cell, d: Cell) {
  var f := () reads c => Box(d.x);
}
lemma DifferentResult(c: Cell) {
  var f: () ~> Box<int> := () reads c => Box(c.x);
  var g: () ~> Box<int> := () reads c => Box(c.x + 1);
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentPre(c: Cell, p: Choice) {
  var f: () ~> int := () requires p.Value? reads c => c.x + p.value;
  var g: () ~> int := () requires true reads c => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires false reads Box(c).value => 0;
  var g: () ~> int := () requires false reads d => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var snapshot := c.x;
  var f: () ~> Box<int> := () reads c => Box(c.x);
  var g: () ~> Box<int> := () reads c => Box(snapshot);
  assert H.Arity0.Pointwise(f, g);
}
lemma Vacuity(c: Cell) requires c.x > 0 {
  var f: () ~> Box<int> := () requires c.x > 0 reads c => Box(Step(c.x));
  var g: () ~> Box<int> := () requires c.x > 0 reads c => Box(c.x + 1);
  H.Arity0.Extensionality(f, g);
  assert f == g && f().value == c.x + 1;
  assert false;
}
lemma FormalVacuity(c: Cell) requires c.x > 0 {
  var f: Cell ~> Box<int> := (d: Cell) requires d.x > 0 reads d => Box(Step(d.x));
  var g: Cell ~> Box<int> := (d: Cell) requires d.x > 0 reads d => Box(d.x + 1);
  H.Arity1.Extensionality<Cell, Box<int>>(f, g);
  assert f == g && f(c).value == c.x + 1;
  assert false;
}
