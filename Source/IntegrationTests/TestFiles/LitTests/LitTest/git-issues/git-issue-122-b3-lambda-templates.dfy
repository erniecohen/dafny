// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Native Boogie lifts alpha-equivalent lambdas to one function. The B3 backend shares
// their templates beyond unary predicates, so both backends report the same results here.

opaque function Inc(x: nat): nat { x + 1 }

predicate CheckThis(p: () -> bool) { p() }

method Revealed() {
  reveal Inc();
  assert CheckThis(() => Inc(1) == 2);
}

method Hidden() {
  assert CheckThis(() => Inc(1) == 2); // error: Inc is opaque here
}

method Comprehension() {
  var s := set i | 0 <= i < 3 :: i * 2;
  assert forall x :: x in s ==> 0 <= x < 6;
}

method ComprehensionFalse() {
  var s := set i | 0 <= i < 3 :: i * 2;
  assert 3 in s; // error
}
