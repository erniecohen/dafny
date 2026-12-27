// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/945): faults of code compiled to Java.

newtype i32 = x: int | -0x8000_0000 <= x < 0x8000_0000
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype u8 = x: int | 0 <= x < 0x100
newtype u16 = x: int | 0 <= x < 0x1_0000

// The remainder of the least value was the divisor instead of 0
method Remainders() {
  var a: i32, b: i64 := -0x8000_0000, -0x8000_0000_0000_0000;
  var one32: i32, two32: i32, one64: i64, two64: i64 := 1, 2, 1, 2;
  assert a % one32 == 0 && a % two32 == 0 && b % one64 == 0 && b % two64 == 0;
  print a % one32, " ", a % two32, " ", b % one64, " ", b % two64, "\n";
  // Controls: remainders that are not 0, and other signs
  var three32: i32, three64: i64 := 3, 3;
  assert a % three32 == 1 && b % three64 == 1;
  print a % three32, " ", b % three64, "\n";
  var m: i32, n: i64 := -7, -7;
  assert m % three32 == 2 && n % three64 == 2 && m % (-three32) == 2 && n % (-three64) == 2;
  print m % three32, " ", n % three64, " ", m % (-three32), " ", n % (-three64), "\n";
  assert (-m) % (-three32) == 1 && (-n) % (-three64) == 1 && (-m) % a == 7 && (-n) % b == 7;
  print (-m) % (-three32), " ", (-n) % (-three64), " ", (-m) % a, " ", (-n) % b, "\n";
  assert m % a == 0x7FFF_FFF9 && n % b == 0x7FFF_FFFF_FFFF_FFF9 && a % a == 0 && b % b == 0;
  print m % a, " ", n % b, " ", a % a, " ", b % b, "\n";
}

// The bound of a slice of 128 or more was a negative number
method Slices() {
  var s := seq(300, i => i);
  var u: u8, v: u16 := 200, 40000;
  assert |s[..u]| == 200 && |s[u..]| == 100 && s[u..][0] == 200;
  print |s[..u]|, " ", |s[u..]|, " ", s[u..][0], "\n";
  var a := new int[300](i => i);
  assert |a[..u]| == 200 && |a[u..]| == 100;
  print |a[..u]|, " ", |a[u..]|, "\n";
  var l := seq(50000, i => i);
  assert |l[v..]| == 10000 && |l[u..v]| == 39800;
  print |l[v..]|, " ", |l[u..v]|, "\n";
}

datatype Option<T> = None | Some(v: T)

// These did not compile
method Characters() {
  var a := new array<char>[1];
  var c := new char[1] ['r'];
  a[0] := c;
  assert a[0][0] == 'r';
  print a[0][0], "\n";
  var y := Some('b');
  var z: char := y.v;
  assert Some('a').v == 'a' && z == 'b' && y.v < 'c' && y.v as int == 98;
  print Some('a').v, " ", Some('a').v == 'a', " ", z, " ", y.v < 'c', " ", y.v as int, "\n";
}

method Main() {
  Remainders();
  Slices();
  Characters();
}
