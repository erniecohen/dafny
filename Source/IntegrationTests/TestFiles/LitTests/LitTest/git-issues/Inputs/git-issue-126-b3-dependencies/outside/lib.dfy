module Lib {
  function F(): int { 1 }
  lemma L() ensures F() == 1 { hide *; while false {} reveal F; }
}
