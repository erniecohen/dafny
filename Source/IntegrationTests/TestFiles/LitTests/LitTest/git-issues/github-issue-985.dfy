// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/985): the compilers did not find the default value, and most of them
// not the target type, of an abstract type of a replaceable module.

module Lib {
  datatype D = D1(x: int) | D2
}
replaceable module Rep {
  type T(0)
  type U(0)<X(0)>
  type W(0)
  type S(0,==)
  type R
  method F() returns (b: array<T>)
  method Show(t: T, u: U<bool>, w: W, s: S)
  method Mk() returns (r: R)
  method See(r: R)
}
module RepBy replaces Rep {
  import Lib
  type T = int
  datatype U<X(0)> = U(x: X, y: int)
  type W = x: int | 5 <= x witness 6
  type S = Lib.D
  class R { const n := 7 }
  method F() returns (b: array<T>) { b := new T[2]; }
  method Show(t: T, u: U<bool>, w: W, s: S) { print t, " ", u, " ", w, " ", s, "\n"; }
  method Mk() returns (r: R) { r := new R; }
  method See(r: R) { print r.n, "\n"; }
}
module UseRep {
  import Rep
  datatype H<A(0)> = H(a: A, t: Rep.T) | HH
  const k: Rep.W
  method G<A(0)>() returns (a: A) { a := *; }
  function Same(t: Rep.T): Rep.T { t }
  method N() {
    var b := Rep.F(); var c := new Rep.T[2]; print b.Length, " ", c.Length, "\n";
    var t: Rep.T; var u: Rep.U<bool>; var w: Rep.W; var s: Rep.S;
    t, u, w, s := *, *, *, *;
    Rep.Show(t, u, w, s);
    t := G<Rep.T>(); u := G<Rep.U<bool>>(); w := G(); s := G<Rep.S>();
    Rep.Show(Same(t), u, k, s);
    var h: H<Rep.S> := H(s, c[0]);
    Rep.Show(h.t, u, w, h.a);
    var q := [s]; var m := map[s := t];
    print s in q, " ", |m|, "\n";
    var r := Rep.Mk(); Rep.See(r);
  }
}
method Main() { UseRep.N(); }
