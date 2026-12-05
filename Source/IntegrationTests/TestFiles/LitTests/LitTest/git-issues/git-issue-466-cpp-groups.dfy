// RUN: %verify --solver-path "%review-z3" --type-system-refresh --member-invariants --recursive-modules "%s" > "%t"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp.py" "%binaryDir/Dafny.dll" "%review-z3" "%S/Inputs" "%t-cpp" >> "%t"
// RUN: %diff "%s.expect" "%t"
// NONUNIFORM: C++ runtime qualification uses independently compiled C# as its oracle.
module A {
  import B
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n - 1) }
  lemma Control() { assert Count(2) == 2; }
}
module B {
  import A
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}
