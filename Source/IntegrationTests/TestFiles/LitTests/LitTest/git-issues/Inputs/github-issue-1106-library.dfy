module Lib {
  datatype D = A(x: int) | B
  function F(n: nat): nat decreases n { if n == 0 then 0 else F(n - 1) }
  lemma L(n: nat) ensures F(n) == 0 { if n > 0 { L(n - 1); } }
  method M(d: D) returns (r: int) { match d case A(x) => r := x; case B => r := 0; }
}
