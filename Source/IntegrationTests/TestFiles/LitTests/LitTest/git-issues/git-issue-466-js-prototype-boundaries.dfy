// RUN: %verify --cores 2 --type-system-refresh --member-invariants --recursive-modules --allow-external-contracts "%s" > "%t-verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-js-prototype-boundaries.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

module {:extern "Native"} A {
  import B
  class {:extern} Cell {
    var Value: int
    constructor {:extern} (value: int) ensures Value == value
    constructor {:extern} Empty() ensures Value == 5
    constructor Body() ensures Value == 7 { Value := 7; }
    function Read(): int reads this { Value }
  }
}
module B { import A }
method {:main} Main() {
  var empty := new A.Cell.Empty();
  var argument := new A.Cell(9);
  var body := new A.Cell.Body();
  assert empty.Read() == 5 && argument.Read() == 9 && body.Read() == 7;
  print empty.Read(), " ", argument.Read(), " ", body.Read(), "\n";
}
