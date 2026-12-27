// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/945, https://github.com/erniecohen/dafny/issues/947,
// https://github.com/erniecohen/dafny/issues/948): the default of a total arrow type was null in generic code.

method Default<T(0)>() returns (t: T) {
  t := *;
}

class Cell<T(0)> {
  var t: T
  constructor () { }
}

method Main() {
  var f := Default<int -> int>();
  var x := f(3);
  assert x == f(3);
  print x == f(3), "\n";
  var g := Default<() -> bool>();
  var y := g();
  assert y == g();
  print y == g(), "\n";
  var h := Default<(int, bool) -> char>();
  var z := h(1, true);
  assert z == h(1, true);
  print z == h(1, true), "\n";
  var c := new Cell<int -> seq<int>>();
  var w := c.t(1);
  assert w == c.t(1);
  print w == c.t(1), "\n";

  // The default of the other arrow types is null, in generic code and elsewhere
  PrintDefault<int ~> int>();
  PrintDefault<int --> int>();
  PrintDefault<(int, bool) ~> int>();
  PrintDefault<() --> int>();
}

method PrintDefault<T(0)>() {
  var t: T := *;
  print t, "\n";
}
