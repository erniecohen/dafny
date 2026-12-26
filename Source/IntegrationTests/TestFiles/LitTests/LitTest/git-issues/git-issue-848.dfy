// RUN: %exits-with 4 %baredafny verify --cores 1 --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method SeveralChecks(x: int) {
  assert x + 1 > x;
  assert x + 2 > x;
}

method ReachableFailure(x: int) {
  assert x - x == 0;
  assert false;
}
