// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/1070: Boogie infers intervals for the
// variables of a program with a loop and assumes them.  It took the product of two
// negative lower bounds as an upper bound of the product, so Product verified and
// Main proved false.

method Product(x: real, y: real) returns (p: real)
  requires -3.0 <= x
  requires -3.0 <= y
  ensures p == x * y
  ensures p <= 9.0 // error: x and y may both be 4.0
{
  p := x * y;
  var i := 0;
  while i < 10 {
    i := i + 1;
  }
}

method Main()
  ensures false // follows from Product's wrong postcondition
{
  var p := Product(4.0, 4.0);
}

// A sound bound is still inferred: the loop has no invariant about i.
method Inferred() {
  var i := 0;
  while i < 10 {
    i := i + 1;
  }
  assert 0 <= i;
}
