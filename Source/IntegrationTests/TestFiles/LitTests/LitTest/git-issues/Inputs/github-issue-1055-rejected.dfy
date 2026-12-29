// See ../github-issue-1055.dfy. The value of a constant is still checked, whether or not the constant is ghost.

module Direct {
  ghost method GhostMethod() { }

  const Print: int := var y := 3; assert true by { print y; } y
  ghost const GhostPrint: int := var y := 3; assert true by { print y; } y
  const Expect: int := var y := 3; assert true by { expect y == 3; } y
  ghost const GhostExpect: int := var y := 3; assert true by { expect y == 3; } y
  const Call: int := var y := 3; assert true by { GhostMethod(); } y
  ghost const GhostCall: int := var y := 3; assert true by { GhostMethod(); } y
  const New: int := var y := 3; assert true by { var o := new object; } y
  ghost const GhostNew: int := var y := 3; assert true by { var o := new object; } y
}

module Loops {
  const Loop: int := var y := 3; assert true by { while true decreases * { } } y
  ghost const GhostLoop: int := var y := 3; assert true by { while true decreases * { } } y
}

module Base {
  const Refined: int
}
module Refinement refines Base {
  ghost const Refined: int := var y := 3; assert true by { print y; } y
}

module Inherited {
  const InBoth: int := var y := 3; assert true by { print y; } y
}
module InheritedRefinement refines Inherited {
  ghost const InBoth: int
}
