// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh=true --general-newtypes=true --member-invariants --default-function-opacity autoRevealDependencies "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --type-system-refresh=true --general-newtypes=true --member-invariants --default-function-opacity autoRevealDependencies --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// A datatype witness does not make B3 prove an invariant obligation that native rejects
// (https://github.com/erniecohen/dafny/issues/765). The witness's type axiom and definition stay out of
// checks that do not read the witness.

predicate Even(x: int) { x % 2 == 0 }

datatype D = D(n: int) {
  invariant Even(n)
  witness D(4)
}

method {:autoRevealDependencies false} NotRevealed() returns (d: D) {
  d := D(4); // Error: Even is not revealed here
}

method Revealed() returns (d: D) {
  d := D(4);
}

method Vacuity() {
  assert false; // Error
}
