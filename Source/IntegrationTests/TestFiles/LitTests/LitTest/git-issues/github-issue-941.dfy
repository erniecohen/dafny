// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/941): the default of a non-null array type was null in generic code.

method Default<T(0)>() returns (t: T) {
  t := *;
}

method ArrayDefault<T(0)>() returns (t: T) {
  var a := new T[1];
  t := a[0];
}

class Cell<T(0)> {
  var t: T
  constructor () { }
}

method Lengths<T(0)>() {
  var a := Default<array<T>>();
  assert a.Length >= 0;
  print a.Length >= 0, " ";
  var b := Default<array2<T>>();
  assert b.Length0 >= 0 && b.Length1 >= 0;
  print b.Length0 >= 0, " ", b.Length1 >= 0, "\n";
}

method Main() {
  var a := Default<array<int>>();
  assert a.Length >= 0;
  print a.Length >= 0, "\n";
  var b := ArrayDefault<array<bool>>();
  assert b.Length >= 0;
  print b.Length >= 0, "\n";
  var c := new Cell<array<int>>();
  assert c.t.Length >= 0;
  print c.t.Length >= 0, "\n";

  // Several dimensions, and arrays of arrays
  var d := Default<array2<int>>();
  assert d.Length0 >= 0 && d.Length1 >= 0;
  print d.Length0 >= 0, " ", d.Length1 >= 0, "\n";
  var e := Default<array3<char>>();
  assert e.Length2 >= 0;
  print e.Length2 >= 0, "\n";
  var f := Default<array<array<bv8>>>();
  assert f.Length >= 0;
  print f.Length >= 0, "\n";

  // The element type is a type parameter
  Lengths<int>();
  Lengths<char>();
  Lengths<seq<int>>();

  // Inside other types. A function gives the same array each time
  var p := Default<(array<nat>, int)>();
  assert p.0.Length >= 0;
  print p.0.Length >= 0, "\n";
  var g := Default<int -> array<int>>();
  var x := g(3);
  assert x == g(3) && x.Length >= 0;
  print x == g(3), " ", x.Length >= 0, "\n";

  // Control: this default may be null
  var n := Default<array?<int>>();
  print n == null || n.Length >= 0, "\n";
}
