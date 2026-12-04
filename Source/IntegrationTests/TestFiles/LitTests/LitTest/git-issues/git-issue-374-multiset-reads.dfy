// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-multiset-reads-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-multiset-reads-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Captured(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads multiset{c, null, c} => Step(c.x);
  var g: () ~> int := () requires 0 < c.x reads {c, null} => c.x + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Parameters(c: Cell) {
  var f: multiset<Cell> ~> int := (m: multiset<Cell>) requires c in m reads m => c.x;
  var g: multiset<Cell> ~> int := (m: multiset<Cell>) requires m[c] > 0 reads m + multiset{} => 0 + c.x;
  H.Arity1.Extensionality<multiset<Cell>, int>(f, g);
}
lemma CapturedBag(m: multiset<Cell>, c: Cell) requires c in m {
  var f: () ~> int := () requires c.x > 0 reads m => c.x;
  var g: () ~> int := () requires 0 < c.x reads m + multiset{} => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma SequenceConversion(cs: seq<Cell>) requires |cs| > 0 {
  var f: () ~> int := () reads multiset(cs) => cs[0].x;
  var g: () ~> int := () reads cs => 0 + cs[0].x;
  H.Arity0.Extensionality(f, g);
}
lemma SetConversion(cs: set<Cell>, c: Cell) requires c in cs {
  var f: () ~> int := () reads multiset(cs) => c.x;
  var g: () ~> int := () reads cs => c.x + 0;
  H.Arity0.Extensionality(f, g);
}
lemma Difference(c: Cell, d: Cell) requires c != d {
  var f: () ~> int := () reads multiset{c, d} - multiset{d} => c.x;
  var g: () ~> int := () reads {c} => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma Multiplicity(cs: seq<Cell>) requires |cs| > 0 {
  var f: () ~> int := () reads multiset(cs) => cs[0].x + |multiset(cs)|;
  var g: () ~> int := () reads cs => |cs| + cs[0].x;
  H.Arity0.Extensionality(f, g);
}
lemma FalsePrecondition(c: Cell) {
  var f: () ~> int := () requires false reads multiset{c, c} => 0;
  var g: () ~> int := () requires false reads {c} => 1;
  H.Arity0.Extensionality(f, g);
}
lemma Quantified(cs: seq<Cell>) {
  var f: () ~> bool := () reads multiset(cs) => forall i | 0 <= i < |cs| :: cs[i].x > 0;
  var g: () ~> bool := () reads cs => !(exists i | 0 <= i < |cs| :: cs[i].x <= 0);
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(cs: seq<Cell>) requires |cs| > 0 {
  var f: T ~> int := (t: T) reads multiset(cs) => cs[0].x;
  var g: T ~> int := (t: T) reads cs => 0 + cs[0].x;
  H.Arity1.Extensionality<T, int>(f, g);
}
lemma Mixed(c: Cell, d: Cell) {
  var f: () ~> int := () reads multiset{c}, {d} => c.x + d.x;
  var g: () ~> int := () reads [c, d] => d.x + c.x;
  H.Arity0.Extensionality(f, g);
}
method Main() {
  var c := new Cell;
  var d := new Cell;
  c.x := 2;
  d.x := 5;
  var f: multiset<Cell> ~> int := (m: multiset<Cell>) requires c in m reads m => c.x + |m|;
  var g: multiset<Cell> ~> int := (m: multiset<Cell>) requires m[c] > 0 reads m + multiset{} => |m| + c.x;
  H.Arity1.Extensionality<multiset<Cell>, int>(f, g);
  expect f(multiset{c, d}) == 4 && g(multiset{c, d}) == 4;
  expect f(multiset{c, c}) == 4 && g(multiset{c, c}) == 4;
  c.x := 7;
  expect f(multiset{c, c}) == 9 && g(multiset{c, c}) == 9;
  expect f(multiset{c}) == 8 && g(multiset{c}) == 8;
  print f(multiset{c, c}), " ", g(multiset{c, c}), "\n";
}
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-multiset-reads-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-374-multiset-reads-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-multiset-reads-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-374-multiset-reads-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-374-multiset-reads-oracle.py" "%t.all.bpl"
