// RUN: %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-map-projections-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-map-projections-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%S/Inputs/git-issue-374-map-projections-oracle.py" "%t.all.bpl"


include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma mapKeys(c: Cell) {
 var f := () requires c.x > 0 reads c => (map[Step(c.x) := 0]).Keys;
 var g := () requires c.x > 0 reads c => (map[c.x + 1 := 0]).Keys;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma mapValues(c: Cell) {
 var f := () requires c.x > 0 reads c => (map[0 := Step(c.x)]).Values;
 var g := () requires c.x > 0 reads c => (map[0 := c.x + 1]).Values;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma mapItems(c: Cell) {
 var f := () requires c.x > 0 reads c => (map[0 := Step(c.x)]).Items;
 var g := () requires c.x > 0 reads c => (map[0 := c.x + 1]).Items;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma imapKeys(c: Cell) {
 var f := () requires c.x > 0 reads c => (imap[Step(c.x) := 0]).Keys;
 var g := () requires c.x > 0 reads c => (imap[c.x + 1 := 0]).Keys;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma imapValues(c: Cell) {
 var f := () requires c.x > 0 reads c => (imap[0 := Step(c.x)]).Values;
 var g := () requires c.x > 0 reads c => (imap[0 := c.x + 1]).Values;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma imapItems(c: Cell) {
 var f := () requires c.x > 0 reads c => (imap[0 := Step(c.x)]).Items;
 var g := () requires c.x > 0 reads c => (imap[0 := c.x + 1]).Items;
 assert H.Arity0.Pointwise(f,g);
 H.Arity0.Extensionality(f,g);
}
lemma Range(c: Cell) {
  var f: () ~> int := () requires c.x > 0 && 0 in map[0 := c.x].Keys reads c => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma KeysFrame(c: Cell) {
  var f: () ~> int := () requires c.x > 0 reads map[c := 0].Keys => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads {c} => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma ValuesFrame(c: Cell) {
  assert 0 in map[0 := c] && map[0 := c][0] == c;
  assert map[0 := c].Values == {c};
  var f: () ~> int := () requires c.x > 0 reads map[0 := c].Values => Step(c.x);
  var g: () ~> int := () requires c.x > 0 reads {c} => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(c: Cell, t: T) {
  var f: () ~> set<T> := () requires c.x > 0 && Step(c.x) > 0 reads c => map[0 := t].Values;
  var g: () ~> set<T> := () requires c.x > 0 reads c => map[0 := t].Values;
  H.Arity0.Extensionality(f, g);
}
lemma Reference(c: Cell, d: Cell) {
  var f: () ~> set<Cell> := () requires c.x > 0 && Step(c.x) > 0 reads c => map[c := d].Keys;
  var g: () ~> set<Cell> := () requires c.x > 0 reads c => map[c := d].Keys;
  H.Arity0.Extensionality(f, g);
}
lemma Nested(c: Cell) {
  var f := () requires c.x > 0 reads c => map[0 := map[Step(c.x) := 0].Keys].Values;
  var g := () requires c.x > 0 reads c => map[0 := map[c.x + 1 := 0].Keys].Values;
  H.Arity0.Extensionality(f, g);
}
lemma Formal(c: Cell) {
  var f: map<int, int> ~> set<int> := (m: map<int, int>) requires c.x > 0 reads c => (if Step(c.x) > 0 then m else map[]).Keys;
  var g: map<int, int> ~> set<int> := (m: map<int, int>) requires c.x > 0 reads c => m.Keys;
  H.Arity1.Extensionality<map<int, int>, set<int>>(f, g);
}
lemma InfiniteGeneric<T>(c: Cell, t: T, d: Cell) {
  var f := () requires c.x > 0 && Step(c.x) > 0 reads c => imap[t := d].Items;
  var g := () requires c.x > 0 reads c => imap[t := d].Items;
  H.Arity0.Extensionality(f, g);
}
lemma ValidSubset(c: Cell) {
  var f: () ~> set<nat> := () requires c.x > 0 reads c => map[Step(c.x) := 0].Keys;
  var g: () ~> set<nat> := () requires c.x > 0 reads c => map[c.x + 1 := 0].Keys;
  H.Arity0.Extensionality(f, g);
}
method ExerciseKeys() {
  var c := new Cell;
  c.x := 2;
  var f := () requires c.x > 0 reads c => map[Step(c.x) := 0].Keys;
  var g := () requires c.x > 0 reads c => map[c.x + 1 := 0].Keys;
  H.Arity0.Extensionality(f, g);
  expect f() == {3} && g() == {3};
  c.x := 7;
  expect f() == {8} && g() == {8};
}
method ExerciseValues() {
  var c := new Cell;
  c.x := 2;
  var f := () requires c.x > 0 reads c => map[0 := Step(c.x)].Values;
  var g := () requires c.x > 0 reads c => map[0 := c.x + 1].Values;
  H.Arity0.Extensionality(f, g);
  expect f() == {3} && g() == {3};
  c.x := 7;
  expect f() == {8} && g() == {8};
}
method ExerciseItems() {
  var c := new Cell;
  c.x := 2;
  var f := () requires c.x > 0 reads c => map[0 := Step(c.x)].Items;
  var g := () requires c.x > 0 reads c => map[0 := c.x + 1].Items;
  H.Arity0.Extensionality(f, g);
  expect f() == {(0, 3)} && g() == {(0, 3)};
  c.x := 7;
  expect f() == {(0, 8)} && g() == {(0, 8)};
}
method Main() {
  ExerciseKeys();
  ExerciseValues();
  ExerciseItems();
  print "map projections agree before and after mutation\n";
}
