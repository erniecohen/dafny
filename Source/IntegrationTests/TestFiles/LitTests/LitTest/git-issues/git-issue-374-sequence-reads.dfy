// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-sequence-reads-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-sequence-reads-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"



include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Singleton(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads [c] => c.x;
  var g: () ~> int := () requires 0 < c.x reads {c} => c.x + 0;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Parameters() {
  var f: seq<Cell> ~> int := (cs: seq<Cell>) requires |cs| > 0 reads cs => cs[0].x;
  var g: seq<Cell> ~> int := (cs: seq<Cell>) requires 0 < |cs| reads cs + [] => 0 + cs[0].x;
  H.Arity1.Extensionality<seq<Cell>, int>(f, g);
}
lemma Captured(cs: seq<Cell>) requires |cs| > 0 {
  var f: () ~> int := () requires cs[0].x > 0 reads cs => cs[0].x;
  var g: () ~> int := () requires 0 < cs[0].x reads cs + [] => 0 + cs[0].x;
  H.Arity0.Extensionality(f, g);
}
lemma DuplicatesAndNull(c: Cell) {
  var f: () ~> int := () reads [c, null, c] => c.x;
  var g: () ~> int := () reads {c, null} => c.x + 0;
  H.Arity0.Extensionality(f, g);
}
lemma FalsePrecondition(c: Cell) {
  var f: () ~> int := () requires false reads [c, c] => 0;
  var g: () ~> int := () requires false reads {c} => 1;
  H.Arity0.Extensionality(f, g);
}
lemma Mixed(c: Cell, d: Cell) {
  var f: () ~> int := () reads [c], {d} => c.x + d.x;
  var g: () ~> int := () reads {c, d} => d.x + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma Slices(c: Cell, d: Cell) {
  // Supply the concrete index witness used by the existing slice membership axiom.
  assert [c, d][..1][0] == c;
  var f: () ~> int := () reads [c, d][..1] => c.x;
  var g: () ~> int := () reads {c} => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma Quantified() {
  var f: seq<Cell> ~> bool := (cs: seq<Cell>) reads cs =>
    forall i | 0 <= i < |cs| :: cs[i].x > 0;
  var g: seq<Cell> ~> bool := (cs: seq<Cell>) reads cs + [] =>
    !(exists i | 0 <= i < |cs| :: cs[i].x <= 0);
  H.Arity1.Extensionality<seq<Cell>, bool>(f, g);
}
lemma Generic<T>(cs: seq<Cell>) requires |cs| > 0 {
  var f: T ~> int := (t: T) reads cs => cs[0].x;
  var g: T ~> int := (t: T) reads cs + [] => 0 + cs[0].x;
  H.Arity1.Extensionality<T, int>(f, g);
}
method Main() {
  var c := new Cell;
  var d := new Cell;
  c.x := 2;
  d.x := 5;
  var f: seq<Cell> ~> int := (cs: seq<Cell>) requires |cs| > 0 reads cs => cs[0].x;
  var g: seq<Cell> ~> int := (cs: seq<Cell>) requires 0 < |cs| reads cs + [] => 0 + cs[0].x;
  H.Arity1.Extensionality<seq<Cell>, int>(f, g);
  expect f([c, d]) == 2 && g([c, d]) == 2;
  expect f([d, c]) == 5 && g([d, c]) == 5;
  c.x := 7;
  expect f([c, c]) == 7 && g([c, c]) == 7;
  expect f([d]) == 5 && g([d]) == 5;
  print f([c]), " ", g([c]), "\n";
}
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-sequence-reads-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-374-sequence-reads-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-sequence-reads-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-374-sequence-reads-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-374-sequence-reads-oracle.py" "%t.all.bpl"
