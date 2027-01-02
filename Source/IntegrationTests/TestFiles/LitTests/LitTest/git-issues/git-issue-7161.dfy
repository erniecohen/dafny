// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// An abstract import is resolved without the declarations that are not exported. It is an error if a name in an exported
// declaration then refers to a different declaration.

module X {
  type T = x: int | x < 100 witness 0
  const N := 3
  datatype D = A | B(n: int)
}

module O {
  module P {
    type T = x: int | x == 7 witness 7
    const N := 7
    datatype D = A | B(n: int)
  }
}

// An abstract import doesn't see the alias P, so P would refer to O.P.
module HiddenAlias {
  import opened O
  import P = X
  export provides c, d, F, O
  const c: P.T := 3 // error
  ghost const d := F()
  ghost function F(): int ensures F() == P.N { P.N } // error
}

// The constructor P.B would be a constructor of O.P.D.
module HiddenConstructor {
  import opened O
  import P = X
  export provides F, O
  ghost predicate F(x: int) ensures F(x) == (P.B(x) == P.B(x)) { true } // error twice
}

// An abstract import doesn't see N, so the pattern N would be a new variable.
module HiddenConstInPattern {
  export provides F
  const N := 3
  ghost function F(x: int): int
    requires x == 0 || x == 3
    ensures F(x) == match x { case 0 => 1 case N => 7 } // error
  {
    if x == 0 then 1 else 7
  }
}

abstract module Y {
  const N: int
}

abstract module YO {
  import P : Y
}

// Two abstract imports of the same module are different from each other.
abstract module HiddenAbstractImport {
  import opened YO
  import P : Y
  export provides F, YO
  ghost function F(): int ensures F() == P.N { P.N } // error
}

abstract module NoReboundNames {
  import opened O
  import P = O.P // hidden, but P then refers to the same module
  import Q : YO
  export
    provides c, F, M, O, Q, N
    reveals It, E
  const N: int
  const c: P.T := 7
  datatype E = Red | Green(n: int)
  function F(x: int): int
    ensures F(x) == match x { case 0 => Q.P.N case y => y }
  {
    if x == 0 then Q.P.N else x
  }
  iterator It() {}
  method M(it: It, e: E) returns (r: int)
    requires it.Valid()
    ensures r == match e { case Red => N case Green(n) => n }
  {
    r := match e { case Red => N case Green(n) => n };
  }
}

abstract module M {
  import A : HiddenAlias
  import A' : HiddenConstructor
  import B : HiddenConstInPattern
  import C : HiddenAbstractImport
  import D : NoReboundNames

  lemma Alias()
    ensures A.F() == 7
  {
  }
}

module AnAlias refines M {
  import A = HiddenAlias
  import X

  lemma False()
    ensures false
  {
    Alias();
    assert A.F() == X.N;
  }
}
