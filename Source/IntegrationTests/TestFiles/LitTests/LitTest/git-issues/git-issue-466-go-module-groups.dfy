// RUN: %verify --cores 2 --solver-path %review-z3 --member-invariants --recursive-modules --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-go-package.py" "%binaryDir/Dafny.dll" "%review-z3" "%S/Inputs" "%t.dir" "%repositoryRoot/Source/DafnyRuntime/DafnyRuntimeGo-gomod" > "%t-gate"
// RUN: %OutputCheck --file-to-check "%t-gate" "%S/Inputs/git-issue-466-go-package.check"

module {:goGroupPackage "Foreign"} P {
  import Q
  function Value(n: int): int { Q.Seed(n) }
}
module Q {
  import P
  function Seed(n: int): int { n }
}
method Control(n: int) { assert P.Value(n) == n; }
