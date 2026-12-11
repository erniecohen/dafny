include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }

// Each marked assertion must fail, while its preceding equality is live.
lemma Vacuity(c: Cell) {
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g;
  assert f() == g();
  assert false;
}

lemma DifferentResults(c: Cell) {
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c => c.x + 1;
  assert H.Arity0.Equal(f, g);
}

lemma DifferentReads(c: Cell, d: Cell)
  requires c != d
{
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c, d => c.x;
  assert H.Arity0.Equal(f, g);
}

lemma DifferentPreconditions() {
  var f: int ~> int := (n: int) requires n >= 0 => n;
  var g: int ~> int := (n: int) requires n > 0 => n;
  assert H.Arity1.Equal(f, g);
}

lemma DifferentDomains() {
  var f: int ~> int := (n: int) => n;
  var g: nat ~> int := (n: nat) => n;
  assert H.Arity1.Pointwise<nat, int>(f, g);
  assert H.Arity1.Equal<nat, int>(f, g);
}

method CurrentHeapIsInsufficient(c: Cell)
  modifies c
{
  var snapshot := c.x;
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c => snapshot;
  assert f() == g() && f.reads() == g.reads();
  assert H.Arity0.Equal(f, g);
}

lemma CallsRemainGuarded(c: Cell) {
  var f: int ~> int := (n: int) requires n >= 0 reads c => c.x + n;
  assert H.Arity1.Equal(f, f);
  assert f(-1) == 0;
}

lemma ReadFrameVacuity(c: Cell) {
  var f: Cell ~> int := (d: Cell) reads c, d => c.x + d.x;
  var g: Cell ~> int := (d: Cell) reads c, d => (c.x + d.x) + 0;
  H.Arity1.Extensionality<Cell, int>(f, g);
  assert f == g;
  assert false;
}
