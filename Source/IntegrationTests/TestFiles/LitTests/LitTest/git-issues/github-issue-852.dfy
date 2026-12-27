// NONUNIFORM: Rust-specific tests
// RUN: %run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %run --target=cs --enforce-determinism "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/852, item 1): a program with real numbers did not compile
// to Rust.  The Rust runtime also printed most decimals wrong, for example 1.5 as 0.6.  C# is run to compare.

datatype D = D(r: real) | E

class C {
  var f: real

  constructor (x: real) {
    f := x;
  }
}

type Positive = r: real | r >= 0.0

newtype Newtype = r: real | r >= 0.0

function Half(x: real): real {
  x / 2.0
}

method Swap(a: real, b: real) returns (c: real, d: real) {
  return b, a;
}

method Main() {
  // Denominators with factors 2, 5, both and others
  print 1.5, " ", 0.25, " ", -0.125, " ", 0.2, " ", 2.04, " ", 1.5375, " ", 0.028, " ", 100.0, " ", 0.0, "\n";
  print 1.0 / 3.0, " ", -5.0 / 6.0, "\n";
  print 123456789012345678901234567890.0625, " ", 0.00000000000000000000001, "\n";

  var x, y: real := 1.5, 0.25;
  print x + y, " ", x - y, " ", x * y, " ", -x, "\n";
  print x / y == 6.0, " ", x == 6.0 / 4.0, " ", x == y, "\n";
  print x < y, " ", x <= y, " ", x > y, " ", x >= y, "\n";

  print Half(x), "\n";
  var c, d := Swap(x, y);
  print c, " ", d, "\n";

  var o := new C(3.75);
  o.f := o.f + 1.0;
  print o.f, "\n";
  print D(0.1), " ", D(0.5) == D(1.0 / 2.0), "\n";
  print [0.5, 0.75], " ", 0.5 in {0.5, 0.75}, " ", map[0.5 := 1][0.5], "\n";
  var a := new real[3](i => 0.5);
  a[1] := 1.25;
  print a[0] + a[1], "\n";

  var p: Positive := 2.5;
  var n: Newtype := 2.5;
  print p + 0.25, " ", n + 0.25, "\n";
}
