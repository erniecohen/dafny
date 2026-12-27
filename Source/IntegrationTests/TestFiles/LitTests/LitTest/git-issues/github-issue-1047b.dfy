// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype --lemma-bindings=true
// RUN: %resolve --type-system-refresh --general-newtypes --lemma-bindings --extended-newtype-bases "%s"

// https://github.com/erniecohen/dafny/issues/1047, for newtypes and for expressions that bind the results of a lemma

module M {
  export Opaque provides T, U, Mk
  export reveals T, U provides Mk
  type T(==)<X(==)> = X
  type U = seq<int>
  function Mk(x: int): T<int> { x }
}

module Library {
  import M`Opaque
  newtype Seq = s: seq<M.T<int>> | true
  newtype Seq' = s: seq<M.T<int>> | true
  newtype Map = m: map<M.T<int>, M.T<bool>> | true
  newtype Set<X(==)> = s: set<M.T<X>> | true
  newtype Outer = s: Seq | true
  function Shift(x: M.T<int>, s: seq<M.T<int>>): seq<M.T<int>> { [x] + s }
  lemma Same(x: M.T<int>) returns (y: M.T<int>) ensures y == x { y := x; }
}

module Client {
  import M
  import Library

  method Sequences(n: Library.Seq, o: Library.Outer) requires |n| > 1 && |o| > 1 {
    var x: int := n[0];
    var y: int := o[1];
    var m: Library.Seq := n[0 := x + 4];
    var s: seq<int> := m as seq<int>;
    var t: seq<int> := o as seq<int>;
    var back := t as Library.Seq;
    var other := n as Library.Seq';
    var u := set z <- m :: z + 1;
    var sliced: Library.Seq := m[1..];
    var counts := multiset(n);
    print x + y, " ", s, " ", t[1..], " ", back, " ", 5 in m, " ", 6 in u, " ", sliced, " ", counts[1], " ", other, "\n";
  }

  method Maps(m: Library.Map, s: Library.Set<int>) requires 3 in m {
    var b: bool := m[3];
    var c: Library.Map := m[4 := !b];
    var k: set<int> := c.Keys as set<int>;
    var d := map x <- c :: x + 1;
    var e: set<int> := s as set<int>;
    print b, " ", c[4], " ", k == {3, 4}, " ", 4 in d, " ", 7 in s, " ", e, "\n";
  }

  ghost function Bound(x: int): int {
    var y := Library.Same(x); y + 1
  }

  method Main() {
    Sequences([1, 2], [3, 4]);
    Maps(map[3 := true], {7});
    print Library.Shift(M.Mk(1), [2]) + [3], "\n";
  }
}
