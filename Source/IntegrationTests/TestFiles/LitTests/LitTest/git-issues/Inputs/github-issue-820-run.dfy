// Used by github-issue-820.dfy: a program that verifies under --legacy-unchecked-declared-witnesses although its
// assertion does not hold when it runs (https://github.com/erniecohen/dafny/issues/820).
module A {
  export provides S, ToInt
  type S(0) = x: int | x > 5 witness *
  function ToInt(s: S): int
    ensures ToInt(s) > 5
  { s }
}

module Client {
  import A

  method Default<X(0)>() returns (x: X) {
    var a := new X[1];
    x := a[0];
  }

  method Main() {
    var s := Default<A.S>();
    var i := A.ToInt(s);
    assert i > 5;
    print "ToInt(s) = ", i, "\n";
  }
}
