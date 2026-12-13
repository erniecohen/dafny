// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --set-comprehension-emptiness --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --set-comprehension-emptiness --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --set-comprehension-emptiness --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --set-comprehension-emptiness --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --set-comprehension-emptiness --show-snippets=false "%S/Inputs/git-issue-374-all-heaps-comprehensions-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --set-comprehension-emptiness --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-all-heaps-comprehensions-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"


include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Empty(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (set i | 0 <= i < |xs| && xs[i] <= c.x) == {} reads c => c.x;
  var g: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x + 0;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma InfiniteSet(c: Cell, xs: seq<int>) {
  var f: () ~> int := () requires (iset i | 0 <= i < |xs| && xs[i] <= c.x) == iset{} reads c => c.x;
  var g: () ~> int := () requires iset{} == (iset i | i < |xs| && 0 <= i && xs[i] <= c.x) reads c => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
lemma MapDomain(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => 0 in (map i | 0 <= i < |xs| :: xs[i] + c.x);
  var g: () ~> bool := () reads c => 0 < |xs|;
  H.Arity0.Extensionality(f, g);
}
lemma InfiniteMap(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => 0 in (imap i | 0 <= i < |xs| :: xs[i] + c.x);
  var g: () ~> bool := () reads c => 0 < |xs|;
  H.Arity0.Extensionality(f, g);
}
lemma GeneralMap(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => (map i | 0 <= i < |xs| :: i+1 := xs[i] + c.x) == map[];
  var g: () ~> bool := () reads c => map[] == (map j | j < |xs| && 0 <= j :: 1+j := c.x + xs[j]);
  H.Arity0.Extensionality(f, g);
}
lemma GeneralInfiniteMap(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => (imap i | 0 <= i < |xs| :: i+1 := xs[i] + c.x) == imap[];
  var g: () ~> bool := () reads c => imap[] == (imap j | j < |xs| && 0 <= j :: 1+j := c.x + xs[j]);
  H.Arity0.Extensionality(f, g);
}
lemma GuardedImage(c: Cell, xs: seq<int>) {
  var f: () ~> bool := () reads c => (set i | 0 <= i < |xs| && xs[i] + c.x > 0 :: Step(xs[i] + c.x)) == {};
  var g: () ~> bool := () reads c => (forall i | 0 <= i < |xs| :: xs[i] + c.x <= 0);
  H.Arity0.Extensionality(f, g);
}
lemma Binary(c: Cell, xs: seq<int>) {
  var f: (Cell, int) ~> bool := (d: Cell, n: int) reads c, d =>
    (set i | 0 <= i < |xs| && xs[i] + n <= c.x + d.x :: i) == {};
  var g: (Cell, int) ~> bool := (d: Cell, n: int) reads {d, c} =>
    (forall i | 0 <= i < |xs| :: xs[i] + n > c.x + d.x);
  H.Arity2.Extensionality<Cell, int, bool>(f, g);
}
lemma Generic<T(!new)>(c: Cell, values: seq<T>) {
  var f: () ~> bool := () reads c => (set t: T | t in values && c.x > 0) == {};
  var g: () ~> bool := () reads c => {} == (set t: T | t in values && c.x > 0);
  H.Arity0.Extensionality(f, g);
}
lemma CapturedReferences(c: Cell, xs: seq<object?>) {
  var f: () ~> int := () requires (set i | 0 <= i < |xs| && xs[i] == null && c.x > 0) == {} reads c => c.x;
  var g: () ~> int := () requires {} == (set i | i < |xs| && 0 <= i && xs[i] == null && c.x > 0) reads c => 0 + c.x;
  H.Arity0.Extensionality(f, g);
}
method Main() {
  var c := new Cell;
  c.x := 2;
  var xs := [3, 5];
  var f: () ~> int := () requires (set i | 0 <= i < |xs| && xs[i] <= c.x) == {} reads c => c.x;
  var g: () ~> int := () requires (forall i | 0 <= i < |xs| :: xs[i] > c.x) reads c => c.x + 0;
  H.Arity0.Extensionality(f, g);
  expect f() == 2 && g() == 2;
  var m := () reads c => map i | 0 <= i < |xs| :: i+1 := xs[i] + c.x;
  expect m() == map[1 := 5, 2 := 7];
  c.x := 4;
  expect (set i | 0 <= i < |xs| && xs[i] <= c.x) == {0};
  expect m() == map[1 := 7, 2 := 9];
  c.x := 1;
  expect f() == 1 && g() == 1;
  expect m() == map[1 := 4, 2 := 6];
  print f(), " ", g(), " ", m()[1], "\n";
}
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-all-heaps-comprehensions-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --heap-free-lambda-facts --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" "%S/Inputs/git-issue-374-all-heaps-comprehensions-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-all-heaps-comprehensions-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms --heap-free-lambda-facts --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" "%S/Inputs/git-issue-374-all-heaps-comprehensions-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"
// RUN: python3 "%S/Inputs/git-issue-374-all-heaps-oracle.py" "%t.all.bpl"
