include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma NullBody(c: Cell, a: array?<int>) { var f := () reads c => c.x + a.Length; }
lemma NullRange(c: Cell, a: array?<int>) { var f := () requires a.Length > 0 reads c => c.x; }
lemma NullFrame(c: Cell, a: array?<int>) {
  var f := () requires a != null reads (if a.Length > 0 then {c} else {}) => 0;
}
lemma InvalidReceiverIndex(c: Cell, arrays: seq<array<int>>) {
  var f := () reads c => arrays[c.x].Length;
}
lemma MissingReads(c: Cell, d: Cell, a: array<int>) {
  var f := () reads c => d.x + a.Length;
}
lemma InvalidCall(c: Cell, a: array<int>) {
  var f := () reads c => Step(c.x + a.Length);
}
lemma FormationPrecondition(c: Cell, a: array<int>) requires c.x > 0 {
  var f := () reads c => Step(c.x + a.Length);
}
lemma ResultSubset(c: Cell, a: array<int>) requires c.x >= 0 {
  var f: () ~> nat := () reads c => c.x + a.Length;
}
lemma DifferentResult(c: Cell, a: array<int>) {
  var f := () reads c => c.x + a.Length;
  var g := () reads c => c.x + a.Length + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentDimension(c: Cell, a: array2<int>) requires a.Length0 != a.Length1 {
  var f := () reads c => c.x + a.Length0;
  var g := () reads c => c.x + a.Length1;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentRange(c: Cell, a: array<int>) {
  var f := () requires c.x > a.Length reads c => 0;
  var g := () requires c.x >= a.Length reads c => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentFrame(c: Cell, d: Cell, a: array<int>) requires c != d && a.Length > 0 {
  var f := () requires false reads (if a.Length > 0 then {c} else {d}) => 0;
  var g := () requires false reads (if a.Length > 0 then {d} else {c}) => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell, a: array<int>) {
  var saved := c.x;
  var f := () reads c => c.x + a.Length;
  var g := () reads c => saved + a.Length;
  assert H.Arity0.Pointwise(f, g);
}
lemma LengthVacuity(c: Cell, a: array<int>) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma DimensionsVacuity(c: Cell, a: array2<int>) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length0 + a.Length1);
  var g := () requires c.x > 0 reads c => c.x + a.Length0 + a.Length1 + 1;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
lemma GenericVacuity<T>(c: Cell, a: array<T>) requires c.x > 0 {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == g();
  assert false;
}
