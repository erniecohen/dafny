// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/946): programs that gave wrong results, crashed or did not compile
// in Go. Every value printed is asserted first, or follows from the comment beside it.

newtype i8 = x: int | -0x80 <= x < 0x80
newtype i16 = x: int | -0x8000 <= x < 0x8000
newtype i32 = x: int | -0x8000_0000 <= x < 0x8000_0000
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000

// The remainder negated the least value of a signed type, which overflows
method Remainders() {
  var a: i8, a7: i8, an: i8 := -0x80, 7, -1;
  assert a % a7 == 5 && a % a == 0 && a7 % a == 7 && an % a == 127 && an % a7 == 6 && -7 % a7 == 0;
  print a % a7, " ", a % a, " ", a7 % a, " ", an % a, " ", an % a7, " ", -7 % a7, "\n";
  var b: i16, b7: i16, bn: i16 := -0x8000, 7, -1;
  assert b % b7 == 6 && b % b == 0 && b7 % b == 7 && bn % b == 0x7FFF && bn % b7 == 6;
  print b % b7, " ", b % b, " ", b7 % b, " ", bn % b, " ", bn % b7, "\n";
  var c: i32, c7: i32, cn: i32 := -0x8000_0000, 7, -1;
  assert c % c7 == 5 && c % c == 0 && c7 % c == 7 && cn % c == 0x7FFF_FFFF && cn % c7 == 6;
  print c % c7, " ", c % c, " ", c7 % c, " ", cn % c, " ", cn % c7, "\n";
  var d: i64, d7: i64, dn: i64 := -0x8000_0000_0000_0000, 7, -1;
  assert d % d7 == 6 && d % d == 0 && d7 % d == 7 && dn % d == 0x7FFF_FFFF_FFFF_FFFF && dn % d7 == 6;
  print d % d7, " ", d % d, " ", d7 % d, " ", dn % d, " ", dn % d7, "\n";
}

// A map comprehension kept each copy of a key
method Comprehensions() {
  var m := map x | x in [1, 2, 1] :: x := x + 1;
  assert m == map[1 := 2, 2 := 3] && m.Keys == {1, 2};
  assert |m.Keys| == |m|;
  print |m|, " ", m == map[1 := 2, 2 := 3], " ", |m.Items|, "\n";
  var halves := map x | 0 <= x < 6 :: x / 2 := x / 2;
  assert halves == map[0 := 0, 1 := 1, 2 := 2] by {
    assert 0 / 2 == 0 && 2 / 2 == 1 && 4 / 2 == 2;
    assert forall k | k in map[0 := 0, 1 := 1, 2 := 2] :: k == (2 * k) / 2;
  }
  print |halves|, " ", halves == map[0 := 0, 1 := 1, 2 := 2], "\n";
  var pairs := map p: (int, char) | p in [(1, 'a'), (1, 'a'), (1, 'b')] :: p := p.0;
  assert pairs == map[(1, 'a') := 1, (1, 'b') := 1];
  print |pairs|, "\n";
}

// The constructor of each datatype has a parameter with the name of the type
datatype Cell = Cell(cell: int)
datatype Two = A(two: int) | B(two: int, x: int)

method Names() {
  var c := Cell(3);
  assert c.cell == 3 && c == Cell(3);
  print c.cell, " ", c == Cell(3), "\n";
  var t := B(1, 2).(two := 5);
  assert t == B(5, 2);
  print t.two, " ", t, "\n";
}

// The backslashes of a literal were paired wrongly
method Literals() {
  print "a\\'b", " ", "\\\\'\\", " \'", "\"", " ", @"a\'b", "\n"; // a\'b \\'\ '" a\'b
}

// Go computes the constants exactly and rejects those that do not fit
method Constants() {
  var a: bv8, b: bv16, c: bv32, d: bv64 := 200 + 100, 60000 * 2, 0x8000_0001 << 1, 0xFFFF_FFFF_FFFF_FFFF + 1;
  var e: bv8 := 3 - 5;
  assert a == 44 && b == 54464 && d == 0 && e == 254;
  print a, " ", b, " ", c, " ", d, " ", e, "\n"; // c is 2
  var g: bv8, h: bv8 := !(3 as bv8), (200 as bv8) << 1;
  assert g == 252;
  print g, " ", h, "\n"; // h is 144
}

method Main() {
  Remainders();
  Comprehensions();
  Names();
  Literals();
  Constants();
}
