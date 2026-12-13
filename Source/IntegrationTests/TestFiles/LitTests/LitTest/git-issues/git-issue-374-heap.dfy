// RUN: %verify --solver-path "%review-z3" --cores 2 --verify-included-files --additional-axioms --show-snippets=false "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --type-system-refresh=false --general-newtypes=false --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --verify-included-files --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --verify-included-files --function-extensionality-axiom --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%S/Inputs/git-issue-374-heap-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --type-system-refresh=false --general-newtypes=false --show-snippets=false "%S/Inputs/git-issue-374-heap-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%S/Inputs/git-issue-374-heap-malformed.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --type-system-refresh=false --general-newtypes=false --show-snippets=false "%S/Inputs/git-issue-374-heap-malformed.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }

lemma Generic<A, B>(f: A ~> B, g: A ~> B)
  requires H.Arity1.ExactDom(f) && H.Arity1.ExactDom(g)
  requires H.Arity1.Pointwise(f, g)
  ensures f == g
{
  H.Arity1.Extensionality(f, g);
}

lemma Argument() {
  var f: Cell ~> int := (c: Cell) reads c => c.x;
  var g: Cell ~> int := (c: Cell) reads c => 0 + c.x;
  assert H.Arity1.Pointwise<Cell, int>(f, g);
  H.Arity1.Extensionality<Cell, int>(f, g);
  assert f == g;
}

lemma Captured(c: Cell) {
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  assert f == g;
  assert f() == c.x;
}

lemma Binary() {
  var f: (Cell, int) ~> int := (c: Cell, n: int) reads c => c.x + n;
  var g: (Cell, int) ~> int := (c: Cell, n: int) reads c => n + c.x;
  H.Arity2.Extensionality<Cell, int, int>(f, g);
  assert f == g;
}

lemma Ternary() {
  var f: (Cell, int, bool) ~> int := (c: Cell, n: int, b: bool) reads c => if b then c.x + n else c.x;
  var g: (Cell, int, bool) ~> int := (c: Cell, n: int, b: bool) reads c => c.x + (if b then n else 0);
  H.Arity3.Extensionality<Cell, int, bool, int>(f, g);
}

lemma Quaternary() {
  var f: (Cell, int, int, bool) ~> int := (c: Cell, m: int, n: int, b: bool) reads c => c.x + m + n;
  var g: (Cell, int, int, bool) ~> int := (c: Cell, m: int, n: int, b: bool) reads c => n + (m + c.x);
  H.Arity4.Extensionality<Cell, int, int, bool, int>(f, g);
}

lemma Projection(f: Cell ~> int, g: Cell ~> int, c: Cell)
  requires H.Arity1.Pointwise<Cell, int>(f, g)
  ensures f.requires(c) == g.requires(c)
  ensures f.requires(c) ==> f.reads(c) == g.reads(c) && f(c) == g(c)
{}

method PreservedAcrossUpdate(c: Cell)
  modifies c
{
  var f: () ~> int := () reads c => c.x;
  var g: () ~> int := () reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  c.x := c.x + 1;
  assert f == g && f() == g();
}

method Main() {
  var c := new Cell;
  c.x := 4;
  var f := () reads c => c.x;
  var g := () reads c => c.x + 0;
  print f(), " ", g(), "\n";
  c.x := 9;
  print f(), " ", g(), "\n";
}
