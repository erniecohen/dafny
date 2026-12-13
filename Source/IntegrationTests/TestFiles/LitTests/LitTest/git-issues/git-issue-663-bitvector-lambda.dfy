// RUN: %verify --solver-path "%review-z3" "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --solver-path "%review-z3" --additional-axioms --heap-free-lambda-facts "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" "%S/Inputs/git-issue-663-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-663-negative.dfy" >> "%t"
// RUN: %run --no-verify --target cs "%s" >> "%t"
// RUN: %run --no-verify --target js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

class Cell { var x: bv8 }

function Narrow(c: Cell): () ~> bv1 {
  () requires c.x <= 1 reads c => c.x as bv1
}

function Widen(c: Cell): () ~> bv16 {
  () reads c => c.x as bv16
}

function Shift(c: Cell): () ~> bv8 {
  () reads c => c.x << 7
}

// Each conversion must retain its dependence on the source lambda's binder.
function BoundNarrow(): bv8 --> bv1 {
  (v: bv8) requires v <= 1 => v as bv1
}

function BoundWiden(): bv8 -> bv16 {
  (v: bv8) => v as bv16
}

function Nested(c: Cell): bv8 ~> (bv8 ~> bv16) {
  (v: bv8) reads c => (w: bv8) reads c => (c.x as bv16) + (v as bv16) + (w as bv16)
}

function UnderConversion(c: Cell): bv8
  requires c.x <= 1
  reads c
{
  ((() requires c.x <= 1 reads c => c.x as bv1)() as bv8)
}

lemma Values(c: Cell)
  requires c.x <= 1
{
  assert Narrow(c).requires();
  assert Narrow(c)() == c.x as bv1;
  assert Widen(c)() == c.x as bv16;
  assert Shift(c)() == c.x << 7;
  assert BoundNarrow()(0) == 0;
  assert BoundNarrow()(1) == 1;
  assert BoundWiden()(0) == 0;
  assert BoundWiden()(255) == 255;
  assert Nested(c)(1)(2) == (c.x as bv16) + 3;
  assert UnderConversion(c) == c.x;
}

method Main() {
  var c := new Cell;
  c.x := 1;
  expect Narrow(c)() == 1;
  expect Widen(c)() == 1;
  expect Shift(c)() == 128;
  expect BoundNarrow()(1) == 1;
  expect BoundWiden()(255) == 255;
  expect Nested(c)(2)(3) == 6;
  expect UnderConversion(c) == 1;
  print Narrow(c)(), " ", Widen(c)(), " ", Shift(c)(), "\n";
  print BoundNarrow()(0), " ", BoundNarrow()(1), " ", BoundWiden()(255), "\n";
  print Nested(c)(2)(3), "\n";
}
