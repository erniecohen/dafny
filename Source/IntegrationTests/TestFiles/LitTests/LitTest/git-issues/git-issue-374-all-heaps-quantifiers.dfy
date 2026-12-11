// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-all-heaps-quantifiers-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-all-heaps-quantifiers-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
function Boolean(b: bool): bool { b }
lemma Universal(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  var g: () ~> int := () requires !(exists i | 0 <= i < |xs| :: xs[i] <= c.x) reads c => c.x + 0;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma ReferenceSequence(c: Cell, xs: seq<object?>) {
  var f: () ~> int := () requires (forall i | 0 <= i < |xs| && xs[i] != null :: c.x > 0) reads c => c.x;
  var g: () ~> int := () requires !(exists i | 0 <= i < |xs| && xs[i] != null :: c.x <= 0) reads c => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma Existential(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (exists i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  var g: () ~> int := () requires !(forall i | 0 <= i < |xs| :: xs[i] <= c.x) reads c => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma QuantifiedBody(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] > c.x;
  var g: () ~> bool := () reads c => !(exists i | 0 <= i < |xs| :: xs[i] <= c.x);
  H.Arity0.Extensionality(f, g);
}
lemma GuardedCalls(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i | 0 <= i < |xs| ::
    xs[i] + c.x > 0 && Step(xs[i] + c.x) > 1;
  var g: () ~> bool := () reads c => forall i | 0 <= i < |xs| :: xs[i] + c.x > 0;
  H.Arity0.Extensionality(f, g);
}
lemma Binary(c: Cell, xs: seq<int>) {
  var f: (Cell, int) ~> bool := (d: Cell, n: int) reads c, d =>
    exists i | 0 <= i < |xs| :: xs[i] + n > c.x + d.x;
  var g: (Cell, int) ~> bool := (d: Cell, n: int) reads {d, c} =>
    !(forall i | 0 <= i < |xs| :: n + xs[i] <= d.x + c.x);
  H.Arity2.Extensionality<Cell, int, bool>(f, g);
}
lemma MultipleBinders(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => forall i, j | 0 <= i < |xs| && 0 <= j < |xs| ::
    xs[i] <= xs[j] + c.x;
  var g: () ~> bool := () reads c => !(exists i, j | 0 <= i < |xs| && 0 <= j < |xs| ::
    xs[i] > xs[j] + c.x);
  H.Arity0.Extensionality(f, g);
}
lemma BooleanDomain(c: Cell) {
  var f: () ~> bool := () reads c => forall b: bool :: Boolean(b) || c.x > 0;
  var g: () ~> bool := () reads c => !(exists b: bool :: !Boolean(b) && c.x <= 0);
  H.Arity0.Extensionality(f, g);
}
method Main() {
  var c := new Cell;
  c.x := 2;
  var xs := [3, 5];
  var f: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x;
  var g: () ~> int := () requires !(exists i | 0 <= i < |xs| :: xs[i] <= c.x) reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  expect f() == 2 && g() == 2;
  c.x := 4;
  expect !(forall i | 0 <= i < |xs| :: xs[i] > c.x) &&
    (exists i | 0 <= i < |xs| :: xs[i] <= c.x);
  c.x := 1;
  expect f() == 1 && g() == 1;
  print f(), " ", g(), "\n";
}
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-all-heaps-quantifiers-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-374-all-heaps-quantifiers-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-all-heaps-quantifiers-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-374-all-heaps-quantifiers-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-374-all-heaps-oracle.py" "%t.all.bpl"
