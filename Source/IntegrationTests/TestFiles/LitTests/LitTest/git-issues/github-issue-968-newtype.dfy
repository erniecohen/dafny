// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

// Regression (https://github.com/erniecohen/dafny/issues/968): a member of a generic newtype could not use the default of the
// type parameter, because the type descriptor was not passed to it.

newtype N<T(0)> = s: seq<T> | |s| < 100 {
  const k: int := 7
  const z: T
  const arr: array<T>
  static const s0: array<T>
  method M() returns (r: T) {
    r := *;
  }
  static method S() returns (r: T) {
    r := *;
  }
  function F(x: T): (T, T) { (x, z) }
  method Two<U(0)>() returns (r: T, u: U) {
    r := this.M();
    u := *;
  }
}

method Use<Q(0)>(n: N<Q>) {
  var r := n.M();
  var s := N<Q>.S();
  var a, b := n.Two<bool>();
  print r, " ", s, " ", a, " ", b, " ", n.z, " ", n.arr == n.arr, " ", N<Q>.s0 == N<Q>.s0, "\n";
}

method Main() {
  var n: N<int> := [1];
  var r := n.M();
  print r, " ", n.k, " ", n.z, " ", n.F(5), "\n";
  var f := n.F;
  print f(6), "\n";
  Use(n);
  Use([true] as N<bool>);
}
