// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"

// Regression (https://github.com/erniecohen/dafny/issues/946): in Go, the default value of a small bit-vector type was a
// value of the type "int" of Go, so programs halted that used the elements of a new array.
// Rust is left out, because there it is a memory error to read an element of the array "pairs" that has not been set.

datatype Bits = Bits(a: bv16, b: bv8)

method Main() {
  var a := new bv8[3];
  a[0] := 200;
  assert a[0] == 200;
  print a[0], "\n";
  var pairs := new (bv8, int)[2];
  pairs[1] := (7, 8);
  var first := pairs[0].0;
  assert 0 <= first as int < 256;
  print first as int < 256, " ", pairs[1].0, "\n";
  var matrix := new bv8[2, 2];
  matrix[0, 1] := 200;
  assert matrix[0, 1] == 200;
  print matrix[0, 1], "\n";
  var bits := new Bits[1];
  print bits[0].a as int < 0x1_0000, "\n";
}
