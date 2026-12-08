// Checked total-arrow source interfaces, matching the opt-in library.
module T {
  module Arity0 {
    ghost predicate {:functionDomain "exactDom"} ExactDom<B>(f: () -> B)
    ghost predicate {:functionDomain "pointwise"} Pointwise<B>(f: () -> B, g: () -> B)
    ghost predicate {:no_inline} {:functionDomain "equal"} Equal<B>(f: () -> B, g: () -> B) { f == g }
    lemma Extensionality<B>(f: () -> B, g: () -> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f,g)
      ensures f == g
    { assert Equal(f,g); }
  }
  module Arity1 {
    ghost predicate {:functionDomain "exactDom"} ExactDom<A0,B>(f: A0 -> B)
    ghost predicate {:functionDomain "pointwise"} Pointwise<A0,B>(f: A0 -> B, g: A0 -> B)
    ghost predicate {:no_inline} {:functionDomain "equal"} Equal<A0,B>(f: A0 -> B, g: A0 -> B) { f == g }
    lemma Extensionality<A0,B>(f: A0 -> B, g: A0 -> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f,g)
      ensures f == g
    { assert Equal(f,g); }
  }
  module Arity2 {
    ghost predicate {:functionDomain "exactDom"} ExactDom<A0,A1,B>(f: (A0,A1) -> B)
    ghost predicate {:functionDomain "pointwise"} Pointwise<A0,A1,B>(f: (A0,A1) -> B, g: (A0,A1) -> B)
    ghost predicate {:no_inline} {:functionDomain "equal"} Equal<A0,A1,B>(f: (A0,A1) -> B, g: (A0,A1) -> B) { f == g }
    lemma Extensionality<A0,A1,B>(f: (A0,A1) -> B, g: (A0,A1) -> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f,g)
      ensures f == g
    { assert Equal(f,g); }
  }
  module Arity5 {
    ghost predicate {:functionDomain "exactDom"} ExactDom<A0,A1,A2,A3,A4,B>(f: (A0,A1,A2,A3,A4) -> B)
    ghost predicate {:functionDomain "pointwise"} Pointwise<A0,A1,A2,A3,A4,B>(f: (A0,A1,A2,A3,A4) -> B, g: (A0,A1,A2,A3,A4) -> B)
    ghost predicate {:no_inline} {:functionDomain "equal"} Equal<A0,A1,A2,A3,A4,B>(f: (A0,A1,A2,A3,A4) -> B, g: (A0,A1,A2,A3,A4) -> B) { f == g }
    lemma Extensionality<A0,A1,A2,A3,A4,B>(f: (A0,A1,A2,A3,A4) -> B, g: (A0,A1,A2,A3,A4) -> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f,g)
      ensures f == g
    { assert Equal(f,g); }
  }
}
