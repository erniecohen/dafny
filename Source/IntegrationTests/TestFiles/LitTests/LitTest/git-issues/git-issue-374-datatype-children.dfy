// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-datatype-children-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-datatype-children-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%S/Inputs/git-issue-374-datatype-children-oracle.py" "%t.all.bpl"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
datatype Pair = Pair(a: int, b: int)
datatype Choice = Empty | Value(value: int)
datatype Box<T> = Box(value: T)
datatype Chain<T> = Nil | Cons(head: T, tail: Chain<T>)
datatype Positive = Positive(value: nat)
function Step(n: int): int requires n > 0 { n + 1 }
lemma Constructor(c: Cell) {
  var f: () ~> Pair := () requires c.x > 0 reads c => Pair(Step(c.x), 1);
  var g: () ~> Pair := () requires c.x > 0 reads c => Pair(c.x + 1, 1);
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Destructor(c: Cell, p: Pair) {
  var f: () ~> int := () requires c.x + p.a > 0 reads c => Step(c.x + p.a);
  var g: () ~> int := () requires c.x + p.a > 0 reads c => c.x + p.a + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Discriminator(c: Cell, p: Choice) {
  var f: () ~> int := () requires p.Value? && c.x > 0 reads c => Step(c.x);
  var g: () ~> int := () requires p.Value? && c.x > 0 reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma PartialDestructor(c: Cell, p: Choice) {
  var f: () ~> int := () requires p.Value? && c.x + p.value > 0 reads c => Step(c.x + p.value);
  var g: () ~> int := () requires p.Value? && c.x + p.value > 0 reads c => c.x + p.value + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Tuple(c: Cell) {
  var f: () ~> (int, int) := () requires c.x > 0 reads c => (Step(c.x), c.x);
  var g: () ~> (int, int) := () requires c.x > 0 reads c => (c.x + 1, c.x);
  H.Arity0.Extensionality(f, g);
}
lemma Nested(c: Cell) {
  var f: () ~> Box<Pair> := () requires c.x > 0 reads c => Box(Pair(Step(c.x), c.x));
  var g: () ~> Box<Pair> := () requires c.x > 0 reads c => Box(Pair(c.x + 1, c.x));
  H.Arity0.Extensionality(f, g);
}
lemma Recursive(c: Cell) {
  var f: () ~> Chain<int> := () requires c.x > 0 reads c => Cons(Step(c.x), Nil);
  var g: () ~> Chain<int> := () requires c.x > 0 reads c => Cons(c.x + 1, Nil);
  H.Arity0.Extensionality(f, g);
}
lemma SubsetArgument(c: Cell) {
  var f: () ~> Positive := () requires c.x > 0 reads c => Positive(Step(c.x));
  var g: () ~> Positive := () requires c.x > 0 reads c => Positive(c.x + 1);
  H.Arity0.Extensionality(f, g);
}
lemma SubsetDestructor(c: Cell, p: Positive) {
  var f: () ~> int := () requires c.x > 0 reads c => Step(c.x) + p.value;
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1 + p.value;
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(c: Cell, t: T) {
  var f: () ~> (int, T) := () requires c.x > 0 reads c => (Step(c.x), t);
  var g: () ~> (int, T) := () requires c.x > 0 reads c => (c.x + 1, t);
  H.Arity0.Extensionality(f, g);
}
lemma Reference(c: Cell) {
  var f: () ~> (int, Cell) := () requires c.x > 0 reads c => (Step(c.x), c);
  var g: () ~> (int, Cell) := () requires c.x > 0 reads c => (c.x + 1, c);
  H.Arity0.Extensionality(f, g);
}
lemma Frame(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads Box(c).value => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Formal() {
  var f: Cell ~> Pair := (c: Cell) requires c.x > 0 reads c => Pair(Step(c.x), 1);
  var g: Cell ~> Pair := (c: Cell) requires c.x > 0 reads c => Pair(c.x + 1, 1);
  H.Arity1.Extensionality<Cell, Pair>(f, g);
}
method Main() {
  var c := new Cell;
  c.x := 2;
  var f: () ~> Pair := () requires c.x > 0 reads c => Pair(Step(c.x), 1);
  var g: () ~> Pair := () requires c.x > 0 reads c => Pair(c.x + 1, 1);
  H.Arity0.Extensionality(f, g);
  expect f().a == 3 && g().a == 3;
  c.x := 7;
  expect f().a == 8 && g().a == 8;
  print f().a, " ", g().a, "\n";
}
