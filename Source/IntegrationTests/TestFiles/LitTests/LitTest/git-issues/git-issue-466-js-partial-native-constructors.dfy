// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-partial-native-constructors.py" "%binaryDir/Dafny.dll" "%review-z3" "%S/Inputs" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module A {
  import B
  function Count(n: nat): nat { if n == 0 then 0 else 1 + B.Count(n - 1) }
}
module {:extern "NativeOwner", "./NativeOwner.js"} B {
  import A
  class {:extern} Cell {
    constructor {:extern} (ghost erased: int, value: int) ensures Read() == value
    function {:extern} Read(): int
    function Twice(): int { Read() + Read() }
  }
  function Count(n: nat): nat { if n == 0 then 0 else 1 + A.Count(n - 1) }
}
method Positive() {
  var cell := new B.Cell(99, 7);
  assert cell.Twice() == 14;
}
