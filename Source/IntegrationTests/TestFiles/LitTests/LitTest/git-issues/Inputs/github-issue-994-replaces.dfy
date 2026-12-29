// See github-issue-994.dfy.  A replaceable module: with the legacy option, the inferred precondition is a resolution
// error (https://github.com/erniecohen/dafny/issues/979).
replaceable module Pre {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int
}
module PreImpl replaces Pre {
  function {:autoReq} f(x: int): int { Div(x) } // error
}
module PreClient { import Pre
  method M() { print Pre.f(0), "\n"; }
}
