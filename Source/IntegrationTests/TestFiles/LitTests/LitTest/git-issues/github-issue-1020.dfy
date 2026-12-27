// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full

// Regression (https://github.com/erniecohen/dafny/issues/1020): the Java code did not compile for a generic newtype that extends a
// generic trait. No backend compiled a newtype with a function by method that overrides a function of a trait.

trait G<X> {
  function Get(x: X): X
  method M(x: X, y: X) returns (r: X, s: X)
}

newtype N<X> extends G<X> = s: seq<X> | true {
  function Get(x: X): X { x }
  method M(x: X, y: X) returns (r: X, s: X) { r, s := y, x; }
}

trait T {
  function F(x: int): int
}

newtype ByMethod extends T = x: int | 0 <= x < 100 {
  function F(x: int): int { x + this as int } by method { return x + this as int; }
}

method Main() {
  var n: N<int> := [1, 2];
  var g: G<int> := n as G<int>;
  var a, b := n.M(5, 6);
  var c, d := g.M(7, 8);
  print n.Get(3), " ", g.Get(4), " ", a, " ", b, " ", c, " ", d, "\n";
  var m: ByMethod := 5;
  var t: T := m as T;
  print m.F(3), " ", t.F(4), "\n";
}
