// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/948): programs that gave wrong results or crashed in C# or Python.
// Every value printed is asserted first, or follows from the comment beside it.

// The receiver of a rotation was written without parentheses, in C# and Python
method Rotations() {
  var x: bv32, y: bv32 := 0x8000_0000, 1;
  assert (x | y).RotateLeft(1) == 3;
  assert (x | y).RotateRight(1) == 0xC000_0000;
  print (x | y).RotateLeft(1), " ", (x | y).RotateRight(1), " ", (x + y).RotateLeft(1), "\n"; // 3 3221225472 3
  print (if x == y then x else y).RotateLeft(4), "\n"; // 16
  var a: bv8, b: bv8 := 0x80, 1;
  assert (a | b).RotateLeft(1) == 3;
  assert (a | b).RotateRight(1) == 0xC0;
  print (a | b).RotateLeft(1), " ", (a | b).RotateRight(1), "\n"; // 3 192
  var g: bv67, h: bv67 := 0x4_0000_0000_0000_0000, 1;
  print (g | h).RotateLeft(1), " ", (g | h).RotateRight(1), "\n"; // 3 110680464442257309696
  // Control: the receiver is a variable, and the operators are shifts
  var z := x | y;
  print z.RotateLeft(1), " ", (a | b) << 1, " ", (a | b) >> 1, "\n"; // 3 2 64
}

datatype D<T(0)> = D(x: int) | E(t: T) {
  method Some() returns (t: T) { t := *; }
}

datatype U<T(0)> = U(x: int, y: int) {
  method Some() returns (t: T) { t := *; }
}

method MakeD<T(0)>(x: int) returns (d: D<T>)
  ensures d == D(x)
{
  d := D(x);
}

method MakeU<T(0)>(x: int) returns (u: U<T>)
  ensures u == U(x, 0)
{
  u := U(x, 0);
}

// In Python, the hash code of a datatype value included its type descriptors
method Hashes() {
  var d: D<int> := MakeD(1);
  var e: D<int> := D(1);
  assert {d, e} == {e};
  print d == e, " ", |{d, e}|, " ", d in {e}, "\n"; // true 1 true
  var u: U<seq<int>> := MakeU(1);
  var v: U<seq<int>> := U(1, 0);
  assert {u, v} == {v};
  assert map[u := 1] == map[v := 1];
  print |{u, v}|, " ", map[u := 1] == map[v := 1], " ", multiset{u, v}[u], "\n"; // 1 true 2
  // Control: different values
  print |{d, D(2)}|, " ", D(2) in {d}, "\n"; // 2 false
}

newtype uint8 = x: int | 0 <= x < 0x100
newtype uint64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000

// In C#, the cardinality of a multiset was limited to 2^63 - 1
method Cardinalities() {
  var m := multiset{1};
  m := m[1 := 0xFFFF_FFFF_FFFF_FFFF];
  assert |m| == 0xFFFF_FFFF_FFFF_FFFF;
  print |m| as uint64, "\n"; // 18446744073709551615
  // Control: a small one, and the other collections
  m := m[1 := 200];
  print |m| as uint8, " ", |m| as bv32, " ", |[1]| as uint8, " ", |{1}| as uint64, " ", |map[1 := 2]| as uint64, "\n"; // 200 200 1 1 1
}

method Main() {
  Rotations();
  Hashes();
  Cardinalities();
}
