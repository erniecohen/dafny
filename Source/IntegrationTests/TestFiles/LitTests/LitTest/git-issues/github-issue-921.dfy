// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/921): the old resolver crashed on a module that refines one
// with an opaque function that has type parameters, if that function is in a class or another type.

module A {
  class K {
    opaque function G<X>(x: X): X { x }
    static opaque function Static<X, Y>(x: X, y: Y): X { x }
    opaque twostate function TwoState<X>(x: X): X { x }
  }
  class Generic<T(0), U> {
    opaque function One(t: T): T { t }
    opaque function Same<X, Y>(x: X, y: Y): Y { y }
    opaque function More<X, Y, Z>(x: X, t: T): T { t }
  }
  datatype D<T> = D(t: T) {
    opaque function Get<X>(x: X): T { t }
  }
  opaque function TopLevel<X>(x: X): X { x }
  lemma InA(k: K, g: Generic<int, bool>)
    ensures k.G(3) == 3 && g.One(4) == 4
  {
    reveal k.G();
    reveal g.One();
  }
}

module B refines A {
  lemma Revealed(k: K, g: Generic<int, bool>, d: D<int>)
    ensures k.G(3) == 3 && K.Static(1, true) == 1 && g.Same(1, true) && g.More<int, int, int>(1, 2) == 2
    ensures d.Get(true) == d.t && TopLevel(5) == 5
  {
    reveal k.G();
    reveal K.Static();
    reveal g.Same();
    reveal g.More();
    reveal d.Get();
    reveal TopLevel();
  }
  twostate lemma RevealedTwoState(k: K)
    ensures k.TwoState(3) == 3
  {
    reveal k.TwoState();
  }
  lemma Hidden(k: K) ensures k.G(3) == 3 {}  // error
  lemma HiddenInDatatype(d: D<int>) ensures d.Get(true) == d.t {}  // error
}

// A second step
module C refines B {
  lemma RevealedAgain(k: K) ensures k.G(3) == 3 { reveal k.G(); }
  lemma HiddenAgain(k: K) ensures k.G(3) == 3 {}  // error
}
