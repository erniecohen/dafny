// RUN: %verify --cores 2 --solver-path %review-z3 --member-invariants --recursive-modules --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-go-separate-packages.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%S/Inputs" "%t.dir" > "%t-gate"
// RUN: %OutputCheck --file-to-check "%t-gate" "%S/Inputs/git-issue-466-go-separate-packages.check"

module P {
  import Q
  function Value(n: int): int { Q.Seed(n) }
}
module Q {
  import P
  function Seed(n: int): int { n }
}
method Main() {
  assert P.Value(42) == 42;
  print P.Value(42), "\n";
}
