// RUN: %exits-with 4 %verify --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --log-format json "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"

// CHECK: "name": "First.M \(correctness\)"
// CHECK: "outcome": "Verified"
// CHECK: "resourceCount": [1-9][0-9]*
// CHECK: "name": "Second.M \(correctness\)"
// CHECK: "outcome": "Inconclusive"
// CHECK: "resourceCount": [1-9][0-9]*

module First {
  method M(x: int) requires x > 1 {
    assert x > 0;
    assert x >= 1;
  }
}
module Second {
  method M() {
    assert false;
  }
}
