/*******************************************************************************
 * Copyright by the contributors to the Dafny Project
 * SPDX-License-Identifier: MIT
 *******************************************************************************/

/** Explicit extensional equality of heap-reading functions.
    Verify this source with --additional-axioms. Agreement covers every translated
    heap and correctly typed argument, including unallocated states. */
module Std.HeapFunctionDomains {
  module Arity0 {
    ghost predicate {:transparent} {:functionDomain "heapExactDom"} ExactDom<B>(f: () ~> B)

    /** Equal preconditions and reads sets throughout the product in every heap;
        equal results wherever the precondition holds. */
    ghost predicate {:transparent} {:functionDomain "heapPointwise"} Pointwise<B>(f: () ~> B, g: () ~> B)

    ghost predicate {:transparent} {:no_inline} {:functionDomain "heapEqual"} Equal<B>(f: () ~> B, g: () ~> B) { f == g }

    lemma Extensionality<B>(f: () ~> B, g: () ~> B)
      requires ExactDom(f) && ExactDom(g)
      requires Pointwise(f, g)
      ensures f == g
    {
      assert Equal(f, g);
    }
  }
  module Arity1 {
    ghost predicate {:transparent} {:functionDomain "heapExactDom"} ExactDom<A0, B>(f: A0 ~> B)

    /** Equal preconditions and reads sets throughout the product in every heap;
        equal results wherever the precondition holds. */
    ghost predicate {:transparent} {:functionDomain "heapPointwise"} Pointwise<A0, B>(f: A0 ~> B, g: A0 ~> B)

    ghost predicate {:transparent} {:no_inline} {:functionDomain "heapEqual"} Equal<A0, B>(f: A0 ~> B, g: A0 ~> B) { f == g }

    lemma Extensionality<A0, B>(f: A0 ~> B, g: A0 ~> B)
      requires ExactDom(f) && ExactDom(g)
      requires Pointwise(f, g)
      ensures f == g
    {
      assert Equal(f, g);
    }
  }
  module Arity2 {
    ghost predicate {:transparent} {:functionDomain "heapExactDom"} ExactDom<A0, A1, B>(f: (A0, A1) ~> B)

    /** Equal preconditions and reads sets throughout the product in every heap;
        equal results wherever the precondition holds. */
    ghost predicate {:transparent} {:functionDomain "heapPointwise"} Pointwise<A0, A1, B>(f: (A0, A1) ~> B, g: (A0, A1) ~> B)

    ghost predicate {:transparent} {:no_inline} {:functionDomain "heapEqual"} Equal<A0, A1, B>(f: (A0, A1) ~> B, g: (A0, A1) ~> B) { f == g }

    lemma Extensionality<A0, A1, B>(f: (A0, A1) ~> B, g: (A0, A1) ~> B)
      requires ExactDom(f) && ExactDom(g)
      requires Pointwise(f, g)
      ensures f == g
    {
      assert Equal(f, g);
    }
  }
  module Arity3 {
    ghost predicate {:transparent} {:functionDomain "heapExactDom"} ExactDom<A0, A1, A2, B>(f: (A0, A1, A2) ~> B)

    /** Equal preconditions and reads sets throughout the product in every heap;
        equal results wherever the precondition holds. */
    ghost predicate {:transparent} {:functionDomain "heapPointwise"} Pointwise<A0, A1, A2, B>(f: (A0, A1, A2) ~> B, g: (A0, A1, A2) ~> B)

    ghost predicate {:transparent} {:no_inline} {:functionDomain "heapEqual"} Equal<A0, A1, A2, B>(f: (A0, A1, A2) ~> B, g: (A0, A1, A2) ~> B) { f == g }

    lemma Extensionality<A0, A1, A2, B>(f: (A0, A1, A2) ~> B, g: (A0, A1, A2) ~> B)
      requires ExactDom(f) && ExactDom(g)
      requires Pointwise(f, g)
      ensures f == g
    {
      assert Equal(f, g);
    }
  }
  module Arity4 {
    ghost predicate {:transparent} {:functionDomain "heapExactDom"} ExactDom<A0, A1, A2, A3, B>(f: (A0, A1, A2, A3) ~> B)

    /** Equal preconditions and reads sets throughout the product in every heap;
        equal results wherever the precondition holds. */
    ghost predicate {:transparent} {:functionDomain "heapPointwise"} Pointwise<A0, A1, A2, A3, B>(f: (A0, A1, A2, A3) ~> B, g: (A0, A1, A2, A3) ~> B)

    ghost predicate {:transparent} {:no_inline} {:functionDomain "heapEqual"} Equal<A0, A1, A2, A3, B>(f: (A0, A1, A2, A3) ~> B, g: (A0, A1, A2, A3) ~> B) { f == g }

    lemma Extensionality<A0, A1, A2, A3, B>(f: (A0, A1, A2, A3) ~> B, g: (A0, A1, A2, A3) ~> B)
      requires ExactDom(f) && ExactDom(g)
      requires Pointwise(f, g)
      ensures f == g
    {
      assert Equal(f, g);
    }
  }
}
