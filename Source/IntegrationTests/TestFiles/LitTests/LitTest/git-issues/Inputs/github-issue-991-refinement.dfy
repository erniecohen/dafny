// A refining module makes the check for its copy of the derived newtype if it changes either member, and only then.
abstract module A {
  trait Tr {
    lemma L()
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    lemma L() {}
  }
  newtype QQ extends Tr = Q
}
module Unchanged refines A {
}
module ChangedContract refines A {
  trait Tr ... { // error: Q.L does not meet the new postcondition for QQ
    lemma L() ensures this is Q
  }
}
abstract module A1 {
  trait Tr {
    ghost predicate C()
    lemma L() ensures C()
  }
  newtype Q extends Tr = x: int | 0 <= x < 100 {
    ghost predicate C()
    lemma L() ensures C()
  }
  newtype QQ extends Tr = Q
}
module ChangedImplementation refines A1 {
  newtype Q ... {
    ghost predicate C() { true }
    lemma L() ensures C() {}
  }
}
