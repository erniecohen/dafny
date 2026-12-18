// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method RealArithmetic(x: real, n: int)
  requires x == -1.2 && n == -3
{
  assert (x + 0.01) * 100.0 == -119.0;
  assert x / 2.0 == -0.6;
  assert x.Floor == -2;
  assert n as real + 0.001 == -2.999;
  assert ((n as real) as int) == n;
  assert n / 2 == -2 && n % 2 == 1;
}

method ExactDecimal()
{
  assert 10000000000000000.0000000000000001 > 10000000000000000.0;
  assert 1.0 / 3.0 * 3.0 == 1.0;
}

method DivisionCheck(x: real, d: real) returns (r: real)
{
  r := x / d;
}

method IntegralCheck(x: real) returns (n: int)
  requires x == -1.2
{
  n := x as int;
}

method Vacuity(x: real)
  requires x == -1.2
{
  assert x.Floor == -2;
  assert false;
}
