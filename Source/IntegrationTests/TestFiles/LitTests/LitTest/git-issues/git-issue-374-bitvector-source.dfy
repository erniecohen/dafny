// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --verify-included-files --show-snippets=false "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-bitvector-source-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-bitvector-source-negative.dfy" >> "%t"
// RUN: python3 "%S/Inputs/git-issue-374-bitvector-source-oracle.py" "%t.all.bpl"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell {
  var v: bv8
  var w: bv32
  var wide: bv128
  var bit: bv1
  var zero: bv0
}
function Nonzero(v: bv8): bool { v != 0 }
function Next(v: bv8): bv8 requires v != 0 { v + 1 }
function Nonzero32(v: bv32): bool { v != 0 }
function Next32(v: bv32): bv32 requires v != 0 { v + 1 }
function Nonzero128(v: bv128): bool { v != 0 }
function Next128(v: bv128): bv128 requires v != 0 { v + 1 }
function SetBit(v: bv1): bool { v == 1 }
function Flip(v: bv1): bv1 requires v == 1 { !v }
function IsZero(v: bv0): bool { v == 0 }
function Zero(v: bv0): bv0 requires v == 0 { v + 0 }

lemma Captured(c: Cell) {
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  assert H.Arity0.Pointwise(f, g);
  H.Arity0.Extensionality(f, g);
  assert f == g;
  if c.v != 0 { assert f() == c.v + 1; }
}
lemma Argument() {
  var f: Cell ~> bv32 := (c: Cell) requires Nonzero32(c.w) reads c => Next32(c.w);
  var g: Cell ~> bv32 := (c: Cell) requires c.w != 0 reads c => 1 + c.w;
  assert H.Arity1.Pointwise<Cell, bv32>(f, g);
  H.Arity1.Extensionality<Cell, bv32>(f, g);
}
lemma Nullable() {
  var f: Cell? ~> bv128 := (c: Cell?) requires c != null && Nonzero128(c.wide) reads c => Next128(c.wide);
  var g: Cell? ~> bv128 := (c: Cell?) requires c != null && c.wide != 0 reads c => c.wide + 1;
  assert H.Arity1.Pointwise<Cell?, bv128>(f, g);
  H.Arity1.Extensionality<Cell?, bv128>(f, g);
}
lemma OneBit(c: Cell) {
  var f: () ~> bv1 := () requires SetBit(c.bit) reads c => Flip(c.bit);
  var g: () ~> bv1 := () requires c.bit == 1 reads c => !c.bit;
  H.Arity0.Extensionality(f, g);
}
lemma GuardedDivision(c: Cell) {
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => 16 / c.v;
  var g: () ~> bv8 := () requires c.v != 0 reads c => 16 / c.v;
  H.Arity0.Extensionality(f, g);
}
method Preserved(c: Cell)
  modifies c
{
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  H.Arity0.Extensionality(f, g);
  c.v := 255;
  assert f == g && f() == 0 && g() == 0;
}
method Main() {
  var c := new Cell;
  c.v := 3;
  var f: () ~> bv8 := () requires Nonzero(c.v) reads c => Next(c.v);
  var g: () ~> bv8 := () requires c.v != 0 reads c => c.v + 1;
  expect f() == 4 && g() == 4;
  print f(), " ", g(), "\n";
  c.v := 0;
  expect !Nonzero(c.v) && !(c.v != 0);
  print c.v, "\n";
  c.v := 255;
  expect f() == 0 && g() == 0;
  print f(), " ", g(), "\n";
}
