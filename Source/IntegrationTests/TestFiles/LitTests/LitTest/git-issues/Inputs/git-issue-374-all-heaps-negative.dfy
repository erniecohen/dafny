include "git-issue-374-heap-decls.dfy"
class Cell { var x: int
 var n: nat }
function Positive(n: int): bool { n > 0 }
function Step(n: int): int requires n > 0 { n+1 }
function NatValue(n: nat): int { n }
lemma InvalidRange(c: Cell) {
 var f := () requires Step(c.x) > 0 reads c => 0;
}
lemma InvalidBody(c: Cell) {
 var f := () requires c.x >= 0 reads c => Step(c.x);
}
lemma DifferentPre(c: Cell) {
 var f: () ~> int := () requires Positive(c.x) reads c => c.x;
 var g: () ~> int := () requires c.x >= 0 reads c => c.x;
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentResult(c: Cell) {
 var f: () ~> int := () requires Positive(c.x) reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => c.x+2;
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentReads(c: Cell, d: Cell)
 requires c != d
{
 var f: () ~> int := () requires false reads c => 0;
 var g: () ~> int := () requires false reads d => 0;
 assert H.Arity0.Pointwise(f,g);
}
lemma InvalidResultConstraint(c: Cell) {
 var f: () ~> nat := () requires c.x > -2 reads c => c.x;
}
lemma RefinedFieldRetainsGuard(c: Cell) {
 var f: () ~> int := () requires NatValue(c.n) >= 0 reads c => c.n;
 var g: () ~> int := () requires true reads c => c.n;
 assert H.Arity0.Pointwise(f,g);
}
lemma CapturedVacuity(c: Cell)
 requires c.x > 0
{
 var f: () ~> int := () requires Positive(c.x) reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => c.x+1;
 H.Arity0.Extensionality(f,g);
 assert f == g && f() == c.x+1;
 assert false;
}
lemma ArgumentVacuity(c: Cell)
 requires c.x > 0
{
 var f: Cell ~> int := (d: Cell) requires Positive(d.x) reads d => Step(d.x);
 var g: Cell ~> int := (d: Cell) requires d.x > 0 reads d => d.x+1;
 H.Arity1.Extensionality<Cell, int>(f,g);
 assert f == g && f(c) == c.x+1;
 assert false;
}

lemma SnapshotIsOnlyCurrentAgreement(c: Cell) {
 var snapshot := c.x;
 var f: () ~> int := () requires Positive(c.x) reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => snapshot+1;
 assert H.Arity0.Pointwise(f,g);
}

lemma ResultCannotUseFormationHeap(c: Cell)
 requires c.x >= 0
{
 var f: () ~> nat := () reads c => c.x;
}
