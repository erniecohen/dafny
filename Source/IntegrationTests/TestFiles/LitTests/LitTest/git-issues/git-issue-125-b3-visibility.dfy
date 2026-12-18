// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.b3.expect" "%t"

function Offset(i: int): int { i + 5 }
opaque function Twice(i: int): int { 2 * i }

method {:isolate_assertions} EarlierQueryAndLearnedFact(i: int, j: int) {
  assert Offset(i) == i + 5;
  hide Offset;
  assert Offset(i) == i + 5;
  assert Offset(j) == j + 5; // Definition unavailable at the new argument.
}

method {:isolate_assertions} NestedScope(i: int, j: int) {
  hide *;
  {
    reveal Offset();
    assert Offset(i) == i + 5;
  }
  assert Offset(j) == j + 5; // Pop restores the hidden state.
}

method {:isolate_assertions} OpaqueBeforeReveal(i: int) {
  assert Twice(i) == 2 * i; // The opaque definition requires reveal.
}

method {:isolate_assertions} OpaqueAfterReveal(i: int) {
  hide *;
  reveal Twice();
  assert Twice(i) == 2 * i;
  assert false;
}
