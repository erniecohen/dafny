// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method WordArithmetic(x: bv8, y: bv8)
  requires x == 255 && y == 1
{
  assert x + y == 0 && (0 as bv8) - y == x;
  assert x * (2 as bv8) == 254;
  assert x / (3 as bv8) == 85 && x % (4 as bv8) == 3;
  assert !x == 0 && (x & y) == 1 && (x | y) == 255 && (x ^ y) == 254;
  assert y < x && x > y && y <= y && x >= y;
}

method WordShifts(x: bv8, n: int)
  requires x == 129 && n == 8
{
  assert x << 1 == 2 && x >> 1 == 64;
  assert x << n == 0 && x >> n == 0;
}

method WordConversions(x: bv8, n: int)
  requires x == 13 && n == 13
{
  assert (x as int) == n;
  assert (n as bv8) == x;
  assert (x as bv16) == 13;
  assert (x as bv4) == 13;
}

method WordRotations(x: bv8, n: int, y: bv3)
  requires x == 129 && n == 1 && y == 5
{
  assert x.RotateLeft(n) == 3 && x.RotateRight(n) == 192;
  assert x.RotateLeft(8) == x && x.RotateRight(0) == x;
  assert y.RotateLeft(n) == 3 && y.RotateRight(n) == 6;
  assert y.RotateLeft(3) == y && y.RotateRight(0) == y;
}

method EmptyWord(x: bv0)
{
  assert x == 0;
  assert x + x == 0 && x << 0 == 0 && x.RotateRight(0) == 0;
  assert (x as int) == 0;
  assert (x as bv8) == 0;
}

method InvalidWordShift(x: bv8, n: int)
  requires n == 9
{
  assert x << n == 0;
}

method InvalidWordDivision(x: bv8, y: bv8)
  requires y == 0
{
  var q := x / y;
}

method InvalidWordNarrowing(x: bv8)
  requires x == 16
{
  var y := x as bv4;
}

method InvalidWordConversion(n: int)
  requires n == -1
{
  var x := n as bv8;
}

method InvalidWordRotation(x: bv8, n: int)
  requires n == 9
{
  var rotated := x.RotateLeft(n);
}

method WordVacuity(x: bv8, n: int)
  requires x == 255 && n == 1
{
  assert (x + (n as bv8)) == 0;
  assert x as int == 255;
  assert x.RotateRight(n) == 192;
  assert false;
}
