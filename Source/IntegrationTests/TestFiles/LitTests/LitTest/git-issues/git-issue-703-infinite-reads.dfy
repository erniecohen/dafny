// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-703-infinite-reads-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-703-infinite-reads-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-703-infinite-reads-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-703-infinite-reads-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-703-infinite-reads-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-703-infinite-reads-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-703-infinite-reads-oracle.py" "%t.all.bpl"

// Issue 703: infinite (iset) and pure function-valued reads frames in checked
// all-heaps source introduction. Each lemma needs the stronger rule: its lambdas
// have a range or a partial call, or a reference domain.
include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma CapturedRange(c: Cell) {
  ghost var S: iset<Cell> := iset{c};
  var f: () ~> int := () requires c.x > 0 reads S => c.x;
  var g: () ~> int := () requires 0 < c.x reads S => c.x + 0;
  H.Arity0.Extensionality(f, g);
}
lemma CapturedCall(S: iset<Cell>, c: Cell) requires c in S {
  var f: () ~> int := () requires c.x > 0 reads S => Step(c.x);
  var g: () ~> int := () requires 0 < c.x reads S => Step(c.x) + 0;
  H.Arity0.Extensionality(f, g);
}
lemma IsetVersusSet(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads iset{c} => c.x;
  var g: () ~> int := () requires 0 < c.x reads {c} => c.x;
  H.Arity0.Extensionality(f, g);
}
lemma Unions(S: iset<Cell>, T: iset<Cell>, c: Cell) requires c in S {
  var f: () ~> int := () requires c.x > 0 reads S + T => c.x;
  var g: () ~> int := () requires 0 < c.x reads T + S => c.x;
  H.Arity0.Extensionality(f, g);
}
lemma ReferenceDomain(S: iset<Cell>) {
  var f: Cell ~> int := (d: Cell) reads S => 0;
  var g: Cell ~> int := (d: Cell) reads S * S => 0;
  assert H.Arity1.Pointwise<Cell, int>(f, g);
}
lemma Binary(S: iset<Cell>) {
  var f: (int, Cell) ~> int := (i: int, d: Cell) requires i > 0 reads S => i;
  var g: (int, Cell) ~> int := (i: int, d: Cell) requires 0 < i reads S => i + 0;
  assert H.Arity2.Pointwise<int, Cell, int>(f, g);
}
lemma Generic<T>(S: iset<Cell>, c: Cell) requires c in S {
  var f: T ~> int := (t: T) requires c.x > 0 reads S => c.x;
  var g: T ~> int := (t: T) requires 0 < c.x reads S => 0 + c.x;
  H.Arity1.Extensionality<T, int>(f, g);
}
lemma PureFunction(h: bool -> set<Cell>, c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads h, c => c.x;
  var g: () ~> int := () requires 0 < c.x reads h, {c} => c.x;
  H.Arity0.Extensionality(f, g);
}
lemma SequenceFunction(h: int -> seq<Cell>, c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads h, c => c.x;
  var g: () ~> int := () requires 0 < c.x reads h, c => c.x;
  H.Arity0.Extensionality(f, g);
}
method Main() {
  var c := new Cell;
  var d := new Cell;
  c.x := 2;
  d.x := 5;
  ghost var S: iset<Cell> := iset{c, d};
  var f: () ~> int := () requires c.x > 0 reads S => c.x + d.x;
  var g: () ~> int := () requires 0 < c.x reads {c, d} => d.x + c.x;
  H.Arity0.Extensionality(f, g);
  expect f() == 7 && g() == 7;
  c.x := 4;
  expect f() == 9 && g() == 9;
  print f(), " ", g(), "\n";
}
