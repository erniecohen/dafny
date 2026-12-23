// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Nested rotations: each rotation binds its operands, and B3 would halt on a binding inside the right-hand side of
// another, so none is nested. And a postcondition that fails where control falls off the end after a loop is
// reported where native Boogie reports it, at the loop. Both backends give the same report.

method RotateBack(x: bv8, y: bv32) {
  assert x.RotateLeft(3).RotateRight(3) == x;
  assert y.RotateRight(5).RotateLeft(4).RotateLeft(1) == y;
}

method RotateTwice(x: bv8) {
  assert x.RotateLeft(3).RotateLeft(3) == x; // fails
}

method RotateVacuity(x: bv8) {
  assert x.RotateLeft(3).RotateRight(3) == x;
  assert false; // fails
}

method AfterLoop(a: array<int>) requires a.Length > 2 modifies a ensures a[0] == old(a[0]) { // fails at the loop
  var k := 0;
  while k < 3 invariant 0 <= k <= 3 { a[0] := k; k := k + 1; }
}

method AfterLoopHolds(a: array<int>) requires a.Length > 2 modifies a ensures a[0] == old(a[0]) {
  var k := 0;
  while k < 3 invariant 0 <= k <= 3 invariant a[0] == old(a[0]) { a[1] := k; k := k + 1; }
}

method AfterIf(n: int) returns (r: int) ensures r > 0 { // fails
  r := 1;
  if n > 0 { r := n - 1; }
}
