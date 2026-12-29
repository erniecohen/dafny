// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Dafny's axioms for an extreme predicate without parameters quantify over no variables. B3's syntax has no such
// quantifier, so every check that used these axioms was a tool error. Both backends give the same report.

predicate P(i: int) { i == 12 }

least predicate Least() { assert P(12); true }

greatest predicate Greatest() { assert P(12); true }

least predicate LeastNat[nat]() { assert P(12); true }

greatest predicate GreatestNat[nat]() { assert P(12); true }

least predicate LeastFails() { assert P(13); true } // fails

greatest predicate GreatestFails() { assert P(13); true } // fails

least predicate LeastVacuity() { assert P(12); assert false; true } // fails

greatest predicate GreatestVacuity() { assert P(12); assert false; true } // fails

// The axioms themselves: an extreme predicate holds when its prefix does, at some depth or at every one.

least predicate Bounded() { P(12) }

greatest predicate Unbounded() { P(12) }

lemma LeastFromPrefix(k: ORDINAL) requires Bounded#[k]() ensures Bounded() { }

lemma GreatestToPrefix(k: ORDINAL) requires Unbounded() ensures Unbounded#[k]() { }

lemma PrefixVacuity(k: ORDINAL) requires Bounded#[k]() requires Unbounded() {
  assert Bounded() && Unbounded#[k]();
  assert false; // fails
}

lemma LeastAtZero() {
  assert Bounded#[0](); // fails
}
