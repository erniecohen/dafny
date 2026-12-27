// See ../github-issue-1055-names.dfy. "First.x" and "Second.x" were both "Abstract.F()", so "False" verified.

abstract module Abstract {
  function F(): int
  const x: int := F()
  lemma Same() ensures x == F() { }
}
abstract module First refines Abstract {
  import Base = Abstract
  function F(): int { 5 }
  ghost const x: int
  lemma Unrelated() ensures x == Base.F() { }  // error
}
abstract module Second refines Abstract {
  import Base = Abstract
  function F(): int { 6 }
  ghost const x: int
}
abstract module Client {
  import Abstract
  import First
  import Second
  lemma False() ensures false { First.Same(); Second.Same(); assert First.F() == 5 && Second.F() == 6; }  // error
}
