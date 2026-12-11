class Cell { var x: bv8 }

// Original crash witnesses must reach their ordinary well-formedness checks.
function UnboundedNarrow(c: Cell): () ~> bv1 {
  () reads c => c.x as bv1
}

function OutOfRangeShift(c: Cell): () ~> bv8 {
  () reads c => c.x << 9
}

function MissingReads(c: Cell): () ~> bv16 {
  () => c.x as bv16
}

lemma WrongExtraction() {
  var f := (v: bv8) requires v <= 1 => v as bv1;
  assert f(1) == 0;
}

lemma WrongConcatenation() {
  var f := (v: bv8) => v as bv16;
  assert f(1) == 256;
}

lemma WrongShift() {
  var f := (v: bv8) => v << 7;
  assert f(1) == 0;
}

lemma ExtractionVacuity(c: Cell)
  requires c.x <= 1
{
  var f := () requires c.x <= 1 reads c => c.x as bv1;
  assert f() == c.x as bv1;
  assert false;
}

lemma ConcatenationVacuity(c: Cell) {
  var f := () reads c => c.x as bv16;
  assert f() == c.x as bv16;
  assert false;
}
