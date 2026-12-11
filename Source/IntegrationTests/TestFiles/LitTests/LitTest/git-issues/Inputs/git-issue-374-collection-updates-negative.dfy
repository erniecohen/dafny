include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidIndex(c: Cell) {
  var f := () reads c => [0][c.x := 0];
}
lemma InvalidIndexCall(c: Cell) {
  var f := () reads c => [0][Step(c.x) := 0];
}
lemma InvalidSequenceValue(c: Cell) {
  var f := () reads c => [0][0 := Step(c.x)];
}
lemma InvalidMapKeyCall(c: Cell) {
  var f := () reads c => map[0 := 0][Step(c.x) := 0];
}
lemma InvalidMapValue(c: Cell) {
  var f := () reads c => map[0 := 0][0 := Step(c.x)];
}
lemma InvalidMultisetKeyCall(c: Cell) {
  var f := () reads c => multiset{0}[Step(c.x) := 1];
}
lemma InvalidMultiplicity(c: Cell) {
  var f := () reads c => multiset{0}[0 := c.x];
}
lemma InvalidSequenceSubset(c: Cell, s: seq<nat>) requires |s| > 0 {
  var f := () reads c => s[0 := c.x];
}
lemma InvalidMapKeySubset(c: Cell, m: map<nat, int>) {
  var f := () reads c => m[c.x := 0];
}
lemma InvalidMapValueSubset(c: Cell, m: map<int, nat>) {
  var f := () reads c => m[0 := c.x];
}
lemma FormationMultiplicity(c: Cell) requires c.x >= 0 {
  var f := () reads c => multiset{0}[0 := c.x];
}
lemma InvalidRange(c: Cell) {
  var f := () requires [true][c.x := true][0] reads c => 0;
}
lemma InvalidFrameIndex(c: Cell) {
  var f := () requires c.x == 0 reads [c][c.x := c] => 0;
}
lemma InvalidFrameMultiplicity(c: Cell) {
  var f := () requires c.x >= 0 reads multiset{c}[c := c.x] => 0;
}
lemma MissingReads(c: Cell, d: Cell) {
  var f := () reads c => [0][0 := d.x];
}
lemma DifferentResult(c: Cell) {
  var f: () ~> seq<int> := () reads c => [0][0 := c.x];
  var g: () ~> seq<int> := () reads c => [0][0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentRange(c: Cell) {
  var f: () ~> int := () requires [false][0 := c.x > 0][0] reads c => 0;
  var g: () ~> int := () requires c.x >= 0 reads c => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires false reads [c][0 := d] => 0;
  var g: () ~> int := () requires false reads {c} => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var saved := c.x;
  var f: () ~> seq<int> := () reads c => [0][0 := c.x];
  var g: () ~> seq<int> := () reads c => [0][0 := saved];
  assert H.Arity0.Pointwise(f, g);
}
lemma SequenceVacuity(c: Cell) requires c.x > 0 {
  var f: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := Step(c.x)];
  var g: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := c.x + 1];
  H.Arity0.Extensionality(f, g);
  assert f == g && f()[0] == c.x + 1;
  assert false;
}
lemma MapVacuity(c: Cell) requires c.x > 0 {
  var f: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := Step(c.x)];
  var g: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := c.x + 1];
  H.Arity0.Extensionality(f, g);
  assert f == g && f()[0] == c.x + 1;
  assert false;
}
lemma MultisetVacuity(c: Cell) requires c.x > 0 {
  var f: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := Step(c.x)];
  var g: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := c.x + 1];
  H.Arity0.Extensionality(f, g);
  assert f == g && f()[0] == c.x + 1;
  assert false;
}
lemma ResultSubset(c: Cell) requires c.x >= 0 {
  var f: () ~> nat := () reads c => [0][0 := c.x][0];
}
