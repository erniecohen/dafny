// With --prune-unreachable-declarations, the checks of QQ still have the members of the imported module that they use.
module Library {
  trait {:termination false} Tr {
    ghost function F(): (r: int) ensures r == 2
    lemma L() ensures this is Q
    lemma M() ensures F() == 2
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    ghost function F(): int ensures F() == 2 { 2 }
    lemma L() {}
    lemma M() {}
  }
}
module Client {
  import Library
  newtype QQ extends Library.Tr = Library.Q // error: postcondition of Tr.L, but not of Tr.F and Tr.M
}
