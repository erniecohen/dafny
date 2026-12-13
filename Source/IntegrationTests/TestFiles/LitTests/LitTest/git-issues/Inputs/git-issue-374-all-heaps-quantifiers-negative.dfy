include "git-issue-374-heap-decls.dfy"
class Cell { var x: int
  var n: nat }
function Step(n: int): int requires n > 0 { n + 1 }
function NatValue(n: nat): int { n }
lemma InvalidRange(c: Cell, xs: seq<int>) {
  var f := () requires (exists i | 0 <= i < |xs| :: Step(xs[i] + c.x) > 0) reads c => 0;
}
lemma InvalidBody(c: Cell, xs: seq<int>) {
  var f := () reads c => forall i | 0 <= i < |xs| :: Step(xs[i] + c.x) > 0;
}
lemma MissingFrame(c: Cell, d: Cell, xs: seq<int>) {
  var f := () reads c => forall i | 0 <= i < |xs| :: xs[i] > d.x;
}
lemma DifferentPre(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  var g: () ~> int := () requires (exists i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResult(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] > c.x;
  var g: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] >= c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma RefinedField(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: NatValue(c.n) + xs[i] >= xs[i];
  var g: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] == xs[i];
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell, xs: seq<int>) {
  var snapshot := c.x;
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] > c.x;
  var g: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] > snapshot;
  assert H.Arity0.Pointwise(f, g);
}
lemma InvalidResult(c: Cell, xs: seq<int>) requires c.x >= 0 {
  var f: () ~> nat := () reads c => if (forall i | 0 <= i < |xs| :: xs[i] > c.x) then c.x else 0;
}
lemma DifferentReads(c: Cell, d: Cell, xs: seq<int>) requires c != d {
  var f: () ~> int := () requires (exists i | 0 <= i < |xs| :: xs[i] != xs[i]) reads c => 0;
  var g: () ~> int := () requires (exists i | 0 <= i < |xs| :: xs[i] != xs[i]) reads d => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma UniversalVacuity(c: Cell, xs: seq<int>)
  requires forall i | 0 <= i < |xs| :: xs[i] > c.x
{
  var f: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  var g: () ~> int := () requires !(exists i | 0 <= i < |xs| :: xs[i] <= c.x) reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x;
  assert false;
}
lemma BodyVacuity(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] > c.x;
  var g: () ~> bool := () reads c => !(exists i | 0 <= i < |xs| :: xs[i] <= c.x);
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
