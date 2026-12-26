// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/946): in Go, a rotation of a bit-vector type that fills its native
// type divided by zero. The Rust compiler does not support rotations.

method Main() {
  var a: bv8, b: bv16, c: bv32, d: bv64 := 0x81, 0x8001, 0x8000_0001, 0x8000_0000_0000_0001;
  print a.RotateLeft(1), " ", a.RotateRight(1), " ", a.RotateLeft(0), " ", a.RotateLeft(8), " ", a.RotateRight(8), "\n"; // 0x03, 0xC0, then a
  print b.RotateLeft(1), " ", b.RotateRight(1), " ", b.RotateLeft(0), " ", b.RotateLeft(16), " ", b.RotateRight(16), "\n";
  print c.RotateLeft(1), " ", c.RotateRight(1), " ", c.RotateLeft(0), " ", c.RotateLeft(32), " ", c.RotateRight(32), "\n";
  print d.RotateLeft(1), " ", d.RotateRight(1), " ", d.RotateLeft(0), " ", d.RotateLeft(64), " ", d.RotateRight(64), "\n";
  // Control: a type that does not fill its native type
  var e: bv5 := 17;
  print e.RotateLeft(1), " ", e.RotateRight(1), "\n"; // 3, 24
  // The constants of such a type did not fit, either
  var f: bv5 := 31 + 2;
  assert f == 1;
  print f, "\n";
}
