// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-collection-updates-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-collection-updates-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%S/Inputs/git-issue-374-collection-updates-oracle.py" "%t.all.bpl"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Sequence(c: Cell) {
  var f: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := Step(c.x)];
  var g: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma SequenceIndex(c: Cell) {
  var f: () ~> seq<int> := () requires 0 <= c.x < 2 reads c => [0, 0][c.x := Step(c.x + 1)];
  var g: () ~> seq<int> := () requires 0 <= c.x < 2 reads c => [0, 0][c.x := c.x + 2];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Map(c: Cell) {
  var f: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := Step(c.x)];
  var g: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma MapKey(c: Cell) {
  var f: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 1][Step(c.x) := c.x];
  var g: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 1][c.x + 1 := c.x];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma InfiniteMap(c: Cell) {
  var f: () ~> imap<int, int> := () requires c.x > 0 reads c => imap[0 := 0][0 := Step(c.x)];
  var g: () ~> imap<int, int> := () requires c.x > 0 reads c => imap[0 := 0][0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Multiset(c: Cell) {
  var f: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := Step(c.x)];
  var g: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma MultisetKey(c: Cell) {
  var f: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[Step(c.x) := 2];
  var g: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[c.x + 1 := 2];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Nested(c: Cell) {
  var f: () ~> seq<map<int, int>> := () requires c.x > 0 reads c => [map[0 := 0]][0 := map[0 := 0][0 := Step(c.x)]];
  var g: () ~> seq<map<int, int>> := () requires c.x > 0 reads c => [map[0 := 0]][0 := map[0 := 0][0 := c.x + 1]];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Subset(c: Cell, s: seq<nat>) {
  var f: () ~> seq<nat> := () requires |s| > 0 && c.x > 0 reads c => s[0 := Step(c.x)];
  var g: () ~> seq<nat> := () requires |s| > 0 && c.x > 0 reads c => s[0 := c.x + 1];
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Range(c: Cell) {
  var f: () ~> int := () requires [false][0 := c.x > 0][0] reads c => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma SequenceFrame(c: Cell, d: Cell) {
  assert [d][0 := c][0] == c;
  var f: () ~> int := () requires c.x > 0 reads [d][0 := c] => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads {c} => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma MultisetFrame(c: Cell, d: Cell) requires c != d {
  assert multiset{d}[d := 0][c := 1] == multiset{c};
  var f: () ~> int := () requires c.x > 0 reads multiset{d}[d := 0][c := 1] => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads {c} => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(c: Cell, t: T) {
  var f: () ~> seq<T> := () requires c.x > 0 && Step(c.x) > 0 reads c => [t][0 := t];
  var g: () ~> seq<T> := () requires c.x > 0 reads c => [t][0 := t];
  H.Arity0.Extensionality(f, g);
}
lemma Reference(c: Cell, d: Cell) {
  var f: () ~> seq<Cell> := () requires c.x > 0 && Step(c.x) > 0 reads c => [c][0 := d];
  var g: () ~> seq<Cell> := () requires c.x > 0 reads c => [c][0 := d];
  H.Arity0.Extensionality(f, g);
}
lemma Formal(c: Cell) {
  var f: seq<int> ~> seq<int> := (s: seq<int>) requires |s| > 0 && c.x > 0 reads c => s[0 := Step(c.x)];
  var g: seq<int> ~> seq<int> := (s: seq<int>) requires |s| > 0 && c.x > 0 reads c => s[0 := c.x + 1];
  H.Arity1.Extensionality<seq<int>, seq<int>>(f, g);
}
method Main() {
  var c := new Cell;
  c.x := 2;
  var f: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := Step(c.x)];
  var g: () ~> seq<int> := () requires c.x > 0 reads c => [0][0 := c.x + 1];
  var m: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := Step(c.x)];
  var n: () ~> map<int, int> := () requires c.x > 0 reads c => map[0 := 0][0 := c.x + 1];
  var p: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := Step(c.x)];
  var q: () ~> multiset<int> := () requires c.x > 0 reads c => multiset{0}[0 := c.x + 1];
  H.Arity0.Extensionality(f, g);
  H.Arity0.Extensionality(m, n);
  H.Arity0.Extensionality(p, q);
  expect f()[0] == 3 && g()[0] == 3 && m()[0] == 3 && n()[0] == 3 && p()[0] == 3 && q()[0] == 3;
  c.x := 7;
  expect f()[0] == 8 && g()[0] == 8 && m()[0] == 8 && n()[0] == 8 && p()[0] == 8 && q()[0] == 8;
  print f()[0], " ", m()[0], " ", p()[0], "\n";
}
