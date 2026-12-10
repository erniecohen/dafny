// RUN: %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-array-lengths-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --resource-limit 200000 --verification-time-limit 60 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-array-lengths-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%S/Inputs/git-issue-374-array-lengths-oracle.py" "%t.all.bpl"



include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
function Step(n: int): int requires n > 0 { n + 1 }
lemma Length(c: Cell, a: array<int>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Dimensions(c: Cell, a: array2<int>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length0 + a.Length1);
  var g := () requires c.x > 0 reads c => c.x + a.Length0 + a.Length1 + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Nullable<T>(c: Cell, a: array?<T>) {
  var f := () requires a != null && c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires a != null && c.x > 0 reads c => c.x + a.Length + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
}
lemma Cube(c: Cell, a: array3<Cell>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length0 + a.Length1 + a.Length2);
  var g := () requires c.x > 0 reads c => c.x + a.Length0 + a.Length1 + a.Length2 + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Generic<T>(c: Cell, a: array<T>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
}
lemma ReferenceElements(c: Cell, a: array<Cell>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
}
lemma SubsetElements(c: Cell, a: array<nat>) {
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Conditional(c: Cell, a: array<int>, b: array<int>) {
  var f := () requires c.x > 0 reads c => Step(c.x + (if c.x > 1 then a else b).Length);
  var g := () requires c.x > 0 reads c => c.x + (if c.x > 1 then a else b).Length + 1;
  H.Arity0.Extensionality(f, g);
}
lemma SequenceReceiver(c: Cell, arrays: seq<array<int>>) {
  var f := () requires 0 <= c.x < |arrays| reads c => Step(c.x + arrays[c.x].Length + 1);
  var g := () requires 0 <= c.x < |arrays| reads c => c.x + arrays[c.x].Length + 2;
  H.Arity0.Extensionality(f, g);
}
lemma Range(c: Cell, a: array<int>) {
  var f := () requires c.x > a.Length reads c => Step(c.x);
  var g := () requires c.x > a.Length reads c => c.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Frame(c: Cell, d: Cell, a: array<int>) {
  var f := () requires (if a.Length > 0 then c.x > 0 else d.x > 0)
    reads (if a.Length > 0 then {c} else {d}) => if a.Length > 0 then Step(c.x) else Step(d.x);
  var g := () requires (if a.Length > 0 then c.x > 0 else d.x > 0)
    reads (if a.Length > 0 then {c} else {d}) => if a.Length > 0 then c.x + 1 else d.x + 1;
  H.Arity0.Extensionality(f, g);
}
lemma Formal<T>(c: Cell) {
  var f: array<T> ~> int := (a: array<T>) requires c.x > 0 reads c => Step(c.x + a.Length);
  var g: array<T> ~> int := (a: array<T>) requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity1.Extensionality<array<T>, int>(f, g);
}
lemma ValidSubset(c: Cell, a: array<int>) {
  var f: () ~> nat := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g: () ~> nat := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
}
method ExerciseLength() {
  var c := new Cell;
  var a := new int[4];
  c.x := 2;
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length);
  var g := () requires c.x > 0 reads c => c.x + a.Length + 1;
  H.Arity0.Extensionality(f, g);
  expect f() == 7 && g() == 7;
  a[0] := 100;
  c.x := 7;
  expect f() == 12 && g() == 12;
}
method ExerciseDimensions() {
  var c := new Cell;
  var a := new int[2, 3, 4];
  c.x := 2;
  var f := () requires c.x > 0 reads c => Step(c.x + a.Length0 + a.Length1 + a.Length2);
  var g := () requires c.x > 0 reads c => c.x + a.Length0 + a.Length1 + a.Length2 + 1;
  H.Arity0.Extensionality(f, g);
  expect f() == 12 && g() == 12;
  a[0, 0, 0] := 100;
  c.x := 7;
  expect f() == 17 && g() == 17;
}
method Main() {
  ExerciseLength();
  ExerciseDimensions();
  print "array lengths agree before and after mutation\n";
}
