// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-all-heaps-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-all-heaps-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Positive(n: int): bool { n > 0 }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Captured(c: Cell) {
 var f: () ~> int := () requires Positive(c.x) reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => c.x+1;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
 assert f == g;
}
lemma Argument() {
 var f: Cell ~> int := (c: Cell) requires Positive(c.x) reads c => Step(c.x);
 var g: Cell ~> int := (c: Cell) requires c.x > 0 reads c => 1+c.x;
 assert H.Arity1.Pointwise<Cell, int>(f,g);
 H.Arity1.Extensionality<Cell, int>(f,g);
 assert f == g;
}

lemma GuardedRange(c: Cell) {
 var f: () ~> int := () requires c.x > 0 && Step(c.x) > 1 reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => 1 + c.x;
 H.Arity0.Extensionality(f,g);
}
lemma Nullable() {
 var f: Cell? ~> int := (c: Cell?) requires c != null && Positive(c.x) reads c => Step(c.x);
 var g: Cell? ~> int := (c: Cell?) requires c != null && c.x > 0 reads c => 1 + c.x;
 assert H.Arity1.Pointwise(f,g);
 H.Arity1.Extensionality(f,g);
}
lemma Binary(c: Cell) {
 var f: (Cell, int) ~> int := (d: Cell, n: int) requires Positive(c.x + d.x + n) reads c,d => Step(c.x+d.x+n);
 var g: (Cell, int) ~> int := (d: Cell, n: int) requires n+d.x+c.x > 0 reads {d,c} => n+d.x+c.x+1;
 H.Arity2.Extensionality<Cell, int, int>(f,g);
}
class Receiver {
 var x: int
 lemma Same() {
  var f: () ~> int := () requires Positive(x) reads this => Step(x);
  var g: () ~> int := () requires x > 0 reads this => x+1;
  assert H.Arity0.Pointwise(f,g);
  H.Arity0.Extensionality(f,g);
 }
}
class Scalars { var r: real
 var b: bool }
lemma RealAndBoolean(c: Scalars) {
 var f: () ~> real := () requires c.b reads c => c.r + 0.0;
 var g: () ~> real := () requires !!c.b reads c => c.r;
 H.Arity0.Extensionality(f,g);
}
method Main() {
 var c := new Cell;
 c.x := 3;
 var f: () ~> int := () requires Positive(c.x) reads c => Step(c.x);
 var g: () ~> int := () requires c.x > 0 reads c => 1+c.x;
 H.Arity0.Extensionality(f,g);
 expect f() == 4 && g() == 4;
 c.x := -1;
 expect !Positive(c.x) && !(c.x > 0);
 c.x := 8;
 expect f() == 9 && g() == 9;
 print f(), " ", g(), "\n";
}
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-all-heaps-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-374-all-heaps-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-all-heaps-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-374-all-heaps-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-374-all-heaps-oracle.py" "%t.all.bpl"
