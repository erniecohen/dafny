// Refining iterators that satisfy the clauses they inherit and those they add.

module NewBody {
  abstract module A {
    iterator Count(n: nat) yields (x: nat)
      yield ensures x < n
      yield ensures x == |xs| - 1
      ensures |xs| == n
  }
  module B refines A {
    iterator Count...
      yield ensures x <= 2 * |xs|
    {
      var i := 0;
      while i < n
        invariant i <= n && |xs| == i
      {
        yield i;
        i := i + 1;
      }
    }
    method Client() {
      var it := new Count(1);
      var more := it.MoveNext();
      if more {
        assert it.x == 0;
      } else {
        assert |it.xs| == 1;
      }
    }
  }
}

// The base proved its postconditions for the body it gives, and an opaque fact it used stays proved.
module InheritedBody {
  abstract module A {
    predicate P(x: int)
    lemma {:axiom} One() ensures P(1)
    iterator Gen() yields (x: int)
      yield ensures P(x)
      ensures |xs| == 1
    {
      One();
      yield 1;
    }
    iterator Unchanged() yields (x: int)
      yield ensures x == F()
    {
      yield F();
    }
    function F(): int
  }
  module B refines A {
    predicate P(x: int) { x == 1 }
    lemma One() { }
    iterator Gen...
      ensures xs == [1]
    {
      ghost var before := |xs|;
      ...;
      assert before == 0 && |xs| == 1 && P(1);
    }
    iterator Unchanged...
      yield ensures x == 7
    function F(): int { 7 }
  }
  module C refines A {
    function F(): int { 8 }
    iterator Unchanged...
      yield ensures x == 8
  }
}
