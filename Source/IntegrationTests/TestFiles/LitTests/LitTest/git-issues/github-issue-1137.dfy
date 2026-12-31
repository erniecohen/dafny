// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1137): the verifier crashed on a call of a generic function
// whose precondition declares variables by a pattern in a statement.

datatype Pair<T> = Pair(first: T, second: T)

function Same<T(==)>(x: T): int
  requires (assert true by { var (a, b) := (x, x); assert a == b; } true)
{ 0 }

function Nested<T(==)>(x: T, p: Pair<T>): int
  requires (assert true by { var (Pair(a, b), c) := (p, x); assert a == p.first && c == x; } p.first == x)
{ 0 }

ghost function Ghost<T>(x: T): int
  requires (assert true by { ghost var Pair(a, b) := Pair(x, x); assert a == b; } true)
{ 0 }

method Use() {
  var a := Same(3);
  var b := Same("x");
  var c := Nested(3, Pair(3, 4));
  ghost var d := Ghost({1});
}

method WrongUse() {
  var c := Nested(3, Pair(4, 3)); // error: precondition
}

method StillConsistent() {
  var a := Same(3);
  assert false; // error: assertion
}
