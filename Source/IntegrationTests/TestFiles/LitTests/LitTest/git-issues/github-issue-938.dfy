// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/938): the resolver computed the bounds of a newtype with a
// remainder that was not Euclidean, and with the escape sequences of character and string literals as they are written,
// not as what they denote. So the native type it chose did not have all the values of the newtype. The bounds are
// correct if every value below, each at the end of its type, is printed as it is asserted.

// -4 % 2 is 0, not 2
newtype Remainder0 = x: int | -129 + (-4 % 2) <= x < 100
// -4 % -2 is 0, -7 % -2 is 1, -7 % 2 is 1, 7 % -2 is 1
newtype Remainder1 = x: int | -129 + (-4 % -2) <= x < 100 + (-7 % -2) + (-7 % 2) + (7 % -2)
// Control: a remainder of a negative number that is not zero was correct
newtype Remainder2 = x: int | -129 + (-3 % 4) <= x < 100
// '\n' is 10, and 'A' is 65
newtype Escape0 = x: int | 0 <= x < if '\n' < 'A' then 300 else 200
newtype Escape1 = x: int | 0 <= x <= 246 + '\n' as int
// "\n\n" has 2 characters, not 4
newtype Escape2 = x: int | 0 <= x < 260 - 2 * |"\n\n"|
newtype Escape3 = x: int | 0 <= x < if "a\\n"[1] == '\\' && "a\\n"[2] == 'n' then 300 else 200
// Control: a verbatim string has no escape sequences but ""
newtype Verbatim = x: int | 0 <= x < if |@"\n"""| == 3 && @"\n"[0] == '\\' then 300 else 200

method Main() {
  var r0: Remainder0 := -128;
  r0 := r0 - 1;
  assert r0 == -129;
  print r0, "\n";
  var r1: Remainder1 := -128;
  r1 := r1 - 1;
  assert r1 == -129;
  print r1, " ";
  r1 := 102;
  print r1, "\n";
  var r2: Remainder2 := -127;
  r2 := r2 - 1;
  assert r2 == -128;
  print r2, "\n";
  var e0: Escape0 := 255;
  e0 := e0 + 1;
  assert e0 == 256;
  print e0, "\n";
  var e1: Escape1 := 255;
  e1 := e1 + 1;
  assert e1 == 256;
  print e1, "\n";
  var e2: Escape2 := 254;
  e2 := e2 + 1;
  assert e2 == 255;
  print e2, "\n";
  var e3: Escape3 := 255;
  e3 := e3 + 1;
  assert e3 == 256;
  print e3, "\n";
  var v: Verbatim := 255;
  v := v + 1;
  assert v == 256;
  print v, "\n";
}
