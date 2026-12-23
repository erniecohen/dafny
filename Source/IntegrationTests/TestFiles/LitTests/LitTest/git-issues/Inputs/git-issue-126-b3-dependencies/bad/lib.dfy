module Lib {
  function F(): int { 1 }
  lemma L() ensures F() == 2 {}
}
