// See github-issue-994-positive.dfy.  A replacement whose body needs no more than the written precondition.
replaceable module Pre {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int requires x > 0
}
module PreImpl replaces Pre {
  function {:autoReq} f(x: int): int { Div(x) }
}
module PreClient { import Pre
  method M() { print Pre.f(1), "\n"; }
}
