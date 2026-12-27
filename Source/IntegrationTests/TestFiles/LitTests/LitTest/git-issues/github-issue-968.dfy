// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/968): a constant in a generic datatype with a ghost constructor
// was read without the type descriptor that the constant takes (C#, Java, Go), and the default of such a datatype used a type
// descriptor that is not in scope (Java, Go).

datatype G<T(0)> = A(x: T, y: int) | ghost B(a: T, b: T) {
  const k: int := 7
  const z: T
  const viaThis: (T, int) := (z, k)
  const arr: array<T>
  function F(): (T, int) { (z, k) }
  method Get() returns (r: T, a: array<T>) {
    r, a := this.z, arr;
  }
}

// an erased wrapper has the same constants
datatype W<T(0)> = W(x: T) {
  const k: int := 7
  const z: T
  const arr: array<T>
}

datatype H<T(0)> = H(x: T) | ghost HG(y: int)

// the type parameter has no default, and the constant takes no type descriptor
datatype P<T> = P(x: int, t: T) | ghost PG(y: int) {
  const k: int := x0()
  function x0(): int { 8 }
}

method Default<T(0)>() returns (h: H<T>, a: array<H<T>>) {
  h := *;
  a := new H<T>[2];
}

method UseG<T(0)>(g: G<T>) {
  print g.k, " ", g.z, " ", g.viaThis, " ", g.F(), " ", g.arr == g.arr, "\n";
}

method Main() {
  print A(3, 4).k, "\n";
  UseG(A(3, 4));
  UseG(A(true, 4));
  var g := A(3, 4);
  var r, a := g.Get();
  print r, " ", a == g.arr, "\n";
  print W(3).k, " ", W(true).z, " ", W(3).arr == W(3).arr, "\n";
  print P(1, 'c').k, "\n";

  var h: H<int> := *;
  var hs := new H<int>[2];
  print hs.Length, "\n";
  var d, ds := Default<bool>();
  print ds.Length, "\n";
  hs[0] := H(5);
  print hs[0], "\n";
}
