// The module of the derived newtype does not know the contract that the inherited member must satisfy.
module M {
  export provides Q.L, Good reveals Q, Tr
  trait Tr {
    lemma L() ensures Good(this)
  }
  ghost predicate Good(t: Tr) { t is Q }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {}
  }
}
module N {
  import opened M
  newtype QQ extends Tr = Q // error: Tr.L is not exported
}
