// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, a shift of a type with 128 to 255 bits by 128 or more
// shifted in the other direction, and the shift of a constant declaration did not compile.

const three: nat := 3
const c32: bv32 := 5 << three
const c64: bv64 := (5 << three) >> three
const c8: bv8 := 255 >> three
const c200: bv200 := 1 << (three + 150)

method Main() {
  var a: bv200, amount: bv8, i: int := 1, 130, 150;
  print a << 128 == 0x1_0000_0000_0000_0000_0000_0000_0000_0000, " ", (a << 130) >> 129, " ", a << 200, "\n";
  print (a << amount) >> amount, " ", (a << i) >> i, " ", (a << i) >> 148, "\n";
  var b: bv255 := 1;
  print (b << 254) >> 200, " ", b >> 128, "\n"; // 2^54, 0
  // Controls: smaller amounts, and types for which the amount cannot be 128
  print (a << 127) >> 126, "\n";
  var c: bv64, d: bv32, e: bv8 := 1, 1, 0xFF;
  print c << 64, " ", c << 63, " ", d << 32, " ", d << 31, " ", e << 7, " ", e >> 7, " ", e >> 8, "\n";
  print c32, " ", c64, " ", c8, " ", c200 >> 150, "\n";
}
