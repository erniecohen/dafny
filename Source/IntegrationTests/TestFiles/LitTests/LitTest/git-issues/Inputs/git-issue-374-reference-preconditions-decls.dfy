// Checked explicit partial extensionality, as in the opt-in source library.
module P {
  module Arity1 {
    ghost predicate {:functionDomain "partialExactDom"} ExactDom<A0, B>(f: A0 --> B)
    ghost predicate {:functionDomain "partialPointwise"} Pointwise<A0, B>(f: A0 --> B, g: A0 --> B)
    ghost predicate {:no_inline} {:functionDomain "partialEqual"} Equal<A0, B>(f: A0 --> B, g: A0 --> B) { f == g }
    lemma Extensionality<A0, B>(f: A0 --> B, g: A0 --> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f, g)
      ensures f == g
    { assert Equal(f, g); }
  }
  module Arity2 {
    ghost predicate {:functionDomain "partialExactDom"} ExactDom<A0, A1, B>(f: (A0, A1) --> B)
    ghost predicate {:functionDomain "partialPointwise"} Pointwise<A0, A1, B>(f: (A0, A1) --> B, g: (A0, A1) --> B)
    ghost predicate {:no_inline} {:functionDomain "partialEqual"} Equal<A0, A1, B>(f: (A0, A1) --> B, g: (A0, A1) --> B) { f == g }
    lemma Extensionality<A0, A1, B>(f: (A0, A1) --> B, g: (A0, A1) --> B)
      requires ExactDom(f) && ExactDom(g) && Pointwise(f, g)
      ensures f == g
    { assert Equal(f, g); }
  }
}
