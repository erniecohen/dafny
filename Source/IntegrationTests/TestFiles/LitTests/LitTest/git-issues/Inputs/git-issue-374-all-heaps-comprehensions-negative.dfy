include "git-issue-374-heap-decls.dfy"
class Cell { var x: int
  var n: nat }
function Step(n: int): int requires n > 0 { n + 1 }
function NatValue(n: nat): int { n }
lemma InvalidRange(c: Cell, xs: seq<int>) {
  var f := () requires (set i {:nowarn} | 0 <= i < |xs| && Step(xs[i] + c.x) > 0 :: i) == {} reads c => 0;
}
lemma InvalidImage(c: Cell, xs: seq<int>) {
  var f := () reads c => set i {:nowarn} | 0 <= i < |xs| :: Step(xs[i] + c.x);
}
lemma InvalidKey(c: Cell, xs: seq<int>) {
  var f := () reads c => map i {:nowarn} | 0 <= i < |xs| :: Step(xs[i] + c.x) := i;
}
lemma MissingFrame(c: Cell, d: Cell, xs: seq<int>) {
  var f := () reads c => set i {:nowarn} | 0 <= i < |xs| :: xs[i] + d.x;
}
lemma ConflictingKeys(c: Cell) {
  var f := () reads c => map i {:nowarn} | 0 <= i < 2 :: c.x := i;
}
lemma DifferentPre(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (set i {:nowarn} | 0 <= i < |xs| && xs[i] <= c.x) == {} reads c => c.x;
  var g: () ~> int := () requires (set i {:nowarn} | 0 <= i < |xs| && xs[i] < c.x) == {} reads c => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResult(c: Cell) {
  var f: () ~> bool := () reads c => 0 in (map i {:nowarn} | 0 <= i < 1 :: c.x);
  var g: () ~> bool := () reads c => 1 in (map i {:nowarn} | 0 <= i < 1 :: c.x);
  assert H.Arity0.Pointwise(f, g);
}
lemma RefinedField(c: Cell) {
  var f: () ~> bool := () reads c => (map i {:nowarn} | 0 <= i < 1 :: NatValue(c.n))[0] >= 0;
  var g: () ~> bool := () reads c => true;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var snapshot := c.x;
  var f: () ~> bool := () reads c => 0 in (set i {:nowarn} | 0 <= i < 1 :: c.x);
  var g: () ~> bool := () reads c => 0 in (set i {:nowarn} | 0 <= i < 1 :: snapshot);
  assert H.Arity0.Pointwise(f, g);
}
lemma EmptyVacuity(c: Cell, xs: seq<int>)
  requires forall i | 0 <= i < |xs| :: xs[i] > c.x
{
  var f: () ~> int := () requires (set i {:nowarn} | 0 <= i < |xs| && xs[i] <= c.x) == {} reads c => c.x;
  var g: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x;
  assert false;
}
lemma MapVacuity(c: Cell) {
  var f: () ~> bool := () reads c => 0 in (map i {:nowarn} | 0 <= i < 1 :: c.x);
  var g: () ~> bool := () reads c => true;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() && g();
  assert false;
}
