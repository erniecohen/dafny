// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" --input "%S/Inputs/github-issue-898-foreign.cs" >> "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "Foreign"} ForeignModule {
  newtype U8 = x: int | 0 <= x < 256
  class C {
    constructor {:extern} (xs: seq<U8>, n: U8)
  }
  method Main() {
    var m := multiset{1, 1, 2};
    var c := new C([m[1]], m[2]);
  }
}
