include "../git-issue-374-bitvector-source.dfy"
lemma LiveFalse(c: Cell) {
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  H.Arity0.Extensionality(f, g);
  assert f == g;
  if c.v != 0 { assert f() == g(); }
  assert false;
}
lemma LiveFalseAtWraparound(c: Cell)
  requires c.v == 255
{
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  H.Arity0.Extensionality(f, g);
  assert f() == 0 && g() == 0;
  assert false;
}
lemma DifferentPreconditions(c: Cell) {
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v > 1 reads c => c.v + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResults(c: Cell) {
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 2;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentReads(c: Cell, d: Cell)
  requires c != d
{
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c, d => c.v + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var saved := c.v;
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires saved != 0 reads c => saved + 1;
  assert H.Arity0.Pointwise(f, g);
}
lemma InvalidCall(c: Cell)
  requires c.v == 0
{
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  H.Arity0.Extensionality(f, g);
  assert f() == 1;
}
lemma BadDivision(c: Cell) {
  var f: () ~> bv8 := () reads c => 16 / c.v;
}
function Shift(v: bv8, n: bv8): bv8 requires n <= 8 { v << n }
lemma BadShift(c: Cell) {
  var f: () ~> bv8 := () reads c => Shift(c.v, c.v);
}
lemma BadConversion(c: Cell) {
  var f: () ~> bv8 := () reads c => ((c.v as int) + 256) as bv8;
}
lemma BadDereference(c: Cell?) {
  var f: () ~> bv8 := () reads c => c.v + 1;
}
lemma BadResult(c: Cell) {
  var f: () ~> nat := () reads c => (c.v as int) - 1;
}
lemma ZeroWidthIsNotNative(c: Cell) {
  var f: () ~> bv0 := () requires IsZero(c.zero) reads c => Zero(c.zero);
  var g: () ~> bv0 := () reads c => 0;
  H.Arity0.Extensionality(f, g);
}
