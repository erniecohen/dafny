// The default value of D is made with the constructor B, also in the module that declares D.
module M {
  export Opaque provides T
  export reveals T
  type T(0)<X(0)> = X
}
module I {
  import M`Opaque
  datatype D = A(x: M.T<D>) | B(y: int)
  method Default() returns (d: D) { d := *; }
}
module J {
  import M
  import I
  method Default<X(0)>() returns (x: X) { x := *; }
  method Main() {
    var e: I.D := I.B(3);
    var f: I.D := I.A(e);
    var g := I.Default();
    var h := Default<I.D>();
    var a := new I.D[1];
    print e, " ", f, " ", g, " ", h, " ", a[0], "\n";
  }
}
