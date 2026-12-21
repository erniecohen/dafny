module Lib {
  function F(): int { 1 }
  lemma L() ensures F() == 1 {}
  method Outside(n: nat) decreases * {
    var k := n;
    while true decreases * {
      assert n >= 0;
      if k == 7 { while k > 0 decreases * { k := k - 1; } }
    }
  }
}
