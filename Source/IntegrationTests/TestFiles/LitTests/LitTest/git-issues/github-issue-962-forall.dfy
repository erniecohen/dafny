// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/962): a forall statement that saves the array index in a
// temporary did not compile in Java and halted in Go when the index had a native type.

newtype u8 = x: int | 0 <= x < 0x100
newtype i8 = x: int | -0x80 <= x < 0x80
newtype u16 = x: int | 0 <= x < 0x1_0000
newtype i16 = x: int | -0x8000 <= x < 0x8000
newtype u32 = x: int | 0 <= x < 0x1_0000_0000
newtype i32 = x: int | -0x8000_0000 <= x < 0x8000_0000
newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
type small = x: u8 | x < 100

method Main() {
  OneDimension();
  Matrices();
  Elements();
}

method OneDimension() {
  var a := new int[10](i => i);
  forall i: u8 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: i8 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: u16 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: i16 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: u32 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: i32 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: u64 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";
  forall i: i64 | 0 <= i < 9 { a[i] := a[i + 1]; }
  print a[..], "\n";

  var b := new int[4](i => i);
  forall i: small | 0 <= i < 4 { b[3 - i] := b[i]; }
  print b[..], "\n";
  // the index has type int
  forall i | 0 <= i < 4 { b[3 - i] := b[i] + 1; }
  print b[..], "\n";
  // a byte that is negative as a signed byte
  var c := new int[201](i => i);
  forall i: u8 | 150 <= i < 200 { c[i] := c[i + 1]; }
  print c[149], " ", c[150], " ", c[199], " ", c[200], "\n";
}

method Matrices() {
  var m := new int[3, 3]((i, j) => 3 * i + j);
  forall i: u8, j: u64 | 0 <= i < 3 && 0 <= j < 3 { m[i, j] := m[j, i]; }
  print m[0, 0], m[0, 1], m[0, 2], m[1, 0], m[1, 1], m[1, 2], m[2, 0], m[2, 1], m[2, 2], "\n";
  forall i: i16, j: int | 0 <= i < 3 && 0 <= j < 3 { m[i, j] := m[j, i]; }
  print m[0, 0], m[0, 1], m[0, 2], m[1, 0], m[1, 1], m[1, 2], m[2, 0], m[2, 1], m[2, 2], "\n";
}

method Elements() {
  var a := new u8[4];
  a[0], a[1], a[2], a[3] := 3, 2, 1, 4;
  forall i: u8 | 0 <= i < 3 { a[i] := a[i + 1]; }
  print a[..], "\n";
  var b := new bool[2](i => i == 1);
  forall i: u8 | 0 <= i < 1 { b[i] := b[i + 1]; }
  print b[..], "\n";
  var c := new char[2](i => if i == 1 then 'a' else 'b');
  forall i: u8 | 0 <= i < 1 { c[i] := c[i + 1]; }
  print c[..], "\n";
  Generic(7, 8);
}

method Generic<T(0)>(x: T, y: T) {
  var a := new T[2](i => if i == 0 then x else y);
  forall i: u8 | 0 <= i < 2 { a[i] := a[1 - i]; }
  print a[0], " ", a[1], "\n";
  var m := new T[2, 2]((i, j) => if i == 0 then x else y);
  forall i: u8, j: u32 | 0 <= i < 2 && 0 <= j < 2 { m[i, j] := m[j, i]; }
  print m[0, 0], " ", m[0, 1], " ", m[1, 0], " ", m[1, 1], "\n";
}
