// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// The declaration of a function in a refining module can make the function opaque. The "opaque" modifier used to be
// ignored there, although the {:opaque} attribute was not.

module A {
  function Transparent(x: int): int { x + 1 }
  function NoBody(x: int): int
  function Attribute(x: int): int
  predicate P(x: int) { x > 0 }
  function StaysTransparent(x: int): int { x + 1 }
  lemma InA() ensures Transparent(1) == 2 && P(7) {}
  class K {
    static function Static(x: int): int
    twostate function TwoState(x: int): int { x + 1 }
    twostate predicate TwoStateP(x: int) { x > 0 }
  }
}

module B refines A {
  opaque function Transparent(x: int): int ensures Transparent(x) > x
  opaque function NoBody(x: int): int { x + 2 }
  function {:opaque} Attribute(x: int): int { x + 3 }
  opaque predicate P(x: int) ensures x == 1 ==> P(x)
  function StaysTransparent(x: int): int ensures StaysTransparent(x) > x
  class K ... {
    static opaque function Static(x: int): int { x + 4 }
    opaque twostate function TwoState(x: int): int ensures TwoState(x) > x
    opaque twostate predicate TwoStateP(x: int) ensures x == 1 ==> TwoStateP(x)
  }

  lemma Visible() ensures Transparent(1) > 1 && P(1) && StaysTransparent(1) == 2 {}
  lemma Revealed()
    ensures Transparent(1) == 2 && NoBody(1) == 3 && Attribute(1) == 4 && P(7) && K.Static(1) == 5
  {
    reveal Transparent();
    reveal NoBody();
    reveal Attribute();
    reveal P();
    reveal K.Static();
  }
  twostate lemma RevealedTwoState(k: K) ensures k.TwoState(1) == 2 && k.TwoStateP(7) {
    reveal k.TwoState();
    reveal k.TwoStateP();
  }

  lemma HiddenTransparent() ensures Transparent(1) == 2 {}  // error
  lemma HiddenNoBody() ensures NoBody(1) == 3 {}  // error
  lemma HiddenAttribute() ensures Attribute(1) == 4 {}  // error
  lemma HiddenP() ensures P(7) {}  // error
  lemma HiddenStatic() ensures K.Static(1) == 5 {}  // error
  twostate lemma HiddenTwoState(k: K) ensures k.TwoState(1) == 2 {}  // error
  twostate lemma HiddenTwoStateP(k: K) ensures k.TwoStateP(7) {}  // error
}

module Client {
  import B
  lemma Revealed() ensures B.Transparent(1) == 2 { reveal B.Transparent(); }
  lemma Hidden() ensures B.Transparent(1) == 2 {}  // error
}
