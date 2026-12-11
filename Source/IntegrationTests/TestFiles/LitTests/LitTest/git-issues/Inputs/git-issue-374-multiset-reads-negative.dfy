include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma InvalidFrame(cs: seq<Cell>, n: int) {
  var f: () ~> int := () requires false reads multiset{cs[n]} => 0;
}
lemma InvalidRange(c: Cell) {
  var f := () requires Step(c.x) > 0 reads multiset{c} => c.x;
}
lemma InvalidBody(c: Cell) {
  var f := () reads multiset{c} => Step(c.x);
}
lemma MissingFrame(c: Cell, d: Cell) {
  var f := () reads multiset{c} => d.x;
}
lemma DifferentReads(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () requires false reads multiset{c} => 0;
  var g: () ~> int := () requires false reads multiset{d} => 0;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentPre(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads multiset{c} => c.x;
  var g: () ~> int := () requires c.x >= 0 reads multiset{c} => c.x;
  assert H.Arity0.Pointwise(f, g);
}
lemma DifferentResult(c: Cell) {
  var f: () ~> int := () reads multiset{c, c} => c.x + |multiset{c, c}|;
  var g: () ~> int := () reads multiset{c} => c.x + |multiset{c}|;
  assert H.Arity0.Pointwise(f, g);
}
lemma Snapshot(c: Cell) {
  var snapshot := c.x;
  var f: () ~> int := () reads multiset{c} => c.x;
  var g: () ~> int := () reads multiset{c} => snapshot;
  assert H.Arity0.Pointwise(f, g);
}
lemma InvalidResult(c: Cell) requires c.x >= 0 {
  var f: () ~> nat := () reads multiset{c} => c.x;
}
lemma SingletonVacuity(c: Cell) requires c.x > 0 {
  var f: () ~> int := () requires c.x > 0 reads multiset{c} => c.x;
  var g: () ~> int := () requires 0 < c.x reads {c} => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == c.x;
  assert false;
}
lemma FormalVacuity(c: Cell) {
  var f: multiset<Cell> ~> int := (cs: multiset<Cell>) requires c in cs reads cs => c.x;
  var g: multiset<Cell> ~> int := (cs: multiset<Cell>) requires cs[c] > 0 reads cs + multiset{} => 0 + c.x;
  H.Arity1.Extensionality<multiset<Cell>, int>(f, g);
  assert f == g && f(multiset{c}) == g(multiset{c});
  assert false;
}
lemma InvalidConversion(cs: seq<Cell>, n: int) {
  var f: () ~> int := () requires false reads multiset(cs[n..]) => 0;
}
lemma ConvertedVacuity(cs: seq<Cell>) requires |cs| > 0 {
  var f: () ~> int := () reads multiset(cs) => cs[0].x;
  var g: () ~> int := () reads cs => 0 + cs[0].x;
  H.Arity0.Extensionality(f, g);
  assert f == g && f() == cs[0].x;
  assert false;
}
