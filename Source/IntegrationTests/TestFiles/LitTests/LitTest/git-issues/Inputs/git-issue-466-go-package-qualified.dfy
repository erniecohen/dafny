module {:goGroupPackage "Foreign"} A {
  import B
  method {:extern "Foreign", "Ping"} Ping(x: int) returns (r: int) ensures r == x
  method LocalPing() returns (r: int) ensures r == 23 { r := Ping(23); }
  class {:extern "Foreign", "Actual"} Native {
    constructor() {}
    function Local(): int { B.Value() }
  }
}
module B { import A function Value(): int { 3 } }
method Main() {
  var n := new A.Native();
  var x := A.LocalPing();
  assert n.Local() == 3 && x == 23;
  print n.Local(), " ", x, "\n";
}
