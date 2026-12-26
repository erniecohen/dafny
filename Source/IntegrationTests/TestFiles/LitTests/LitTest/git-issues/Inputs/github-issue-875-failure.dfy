// Used by github-issue-875.dfy: where a :- statement without a keyword is not allowed

datatype Outcome = Success(value: int) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Outcome requires Failure? { this }
  function Extract(): int requires Success? { value }
}

function F(): Outcome { Success(1) }

method M() returns (r: Outcome) { r := Success(1); }

iterator I() yields (x: int) {
  x :- F(); // error
  yield;
  while true {
    if x == 0 {
      var y :- M(); // error
    }
  }
  opaque {
    :- F(); // error
  }
  assert true by {
    var z :- F(); // error
  }
}

iterator NoYields() {
  var y :- F(); // error
}

function InFunction(): int {
  assert true by {
    var y :- F(); // error
  }
  0
}

function InFunctionWithKeyword(): int {
  assert true by {
    var y :- assert F(); // fine
  }
  0
}

const c: int := (assert true by { var y :- F(); } 0) // error

method NoOutParameter() {
  var y :- F(); // error
}
