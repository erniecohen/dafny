// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-all-heaps-lets-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-all-heaps-lets-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%S/Inputs/git-issue-374-all-heaps-lets-oracle.py" "%t.all.bpl"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
datatype Pair = Pair(a: int, b: int)
function Step(n: int): int requires n > 0 { n + 1 }
lemma Body(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads c => (var n := c.x; Step(n));
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Range(c: Cell) {
  var f: () ~> int := () requires (var n := c.x; n > 0) reads c => c.x + 1;
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Frame(c: Cell) {
  var f: () ~> int := () reads (var xs := [c]; xs) => c.x;
  var g: () ~> int := () reads [c] => c.x + 0;
  H.Arity0.Extensionality(f, g);
}
lemma Nested(c: Cell) {
  var f: () ~> int := () reads c => (var n := c.x; var m := n + 1; m + 1);
  var g: () ~> int := () reads c => c.x + 2;
  H.Arity0.Extensionality(f, g);
}
lemma Parallel(c: Cell) {
  var f: () ~> int := () reads c => (var n, m := c.x, 2; n + m);
  var g: () ~> int := () reads c => c.x + 2;
  H.Arity0.Extensionality(f, g);
}
lemma Alias(c: Cell) {
  var f: () ~> int := () reads c => (var d := c; d.x);
  var g: () ~> int := () reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
}
lemma Pattern(c: Cell, p: Pair) {
  var f: () ~> int := () reads c => (var Pair(a, b) := p; c.x + a + b);
  var g: () ~> int := () reads c => (var Pair(a, b) := p; b + a + c.x);
  H.Arity0.Extensionality(f, g);
}
lemma RefinedBinding(c: Cell) {
  var f: () ~> int := () requires c.x >= 0 reads c => (var n: nat := c.x; n + 1);
  var g: () ~> int := () requires 0 <= c.x reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(c: Cell) {
  var f: T ~> int := (t: T) reads c => (var n := c.x; n + 1);
  var g: T ~> int := (t: T) reads c => c.x + 1;
  H.Arity1.Extensionality<T, int>(f, g);
}
method Main() {
  var c := new Cell;
  c.x := 2;
  var f: () ~> int := () reads c => (var n := c.x; n + 1);
  var g: () ~> int := () reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
  expect f() == 3 && g() == 3;
  c.x := 7;
  expect f() == 8 && g() == 8;
  print f(), " ", g(), "\n";
}
