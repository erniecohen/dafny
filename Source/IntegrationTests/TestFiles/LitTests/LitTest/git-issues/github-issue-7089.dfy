// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The elements of an array satisfy the constraint of the element type also if the type of the array is a synonym

type NatArray = array<nat>
type Array<X> = array<X>
type NatMatrix = array2<nat>
type Same<X> = X
type NonEmpty = a: array<nat> | a.Length > 0 witness *

method Negative() returns (r: int)
  ensures r == -1
{
  r := -1;
}

method Generic(a: Array<nat>)
  requires a.Length > 0
  modifies a
{
  a[0] := Negative(); // error: not a nat
}

method NoParameters(a: NatArray)
  requires a.Length > 0
  modifies a
{
  a[0] := Negative(); // error: not a nat
}

method Matrix(a: NatMatrix)
  requires a.Length0 > 0 && a.Length1 > 0
  modifies a
{
  a[0, 0] := Negative(); // error: not a nat
}

method Nested(a: Same<Array<nat>>)
  requires a.Length > 0
  modifies a
{
  a[0] := Negative(); // error: not a nat
}

method SubsetType(a: NonEmpty)
  modifies a
{
  a[0] := Negative(); // error: not a nat
}

method Valid(a: Array<int>, b: Array<nat>)
  requires a.Length > 0 && b.Length > 0 && a as object != b as object
  modifies a, b
{
  a[0] := Negative();
  b[0] := Zero();
  assert a[0] == -1;
}

method Zero() returns (r: int)
  ensures r == 0
{
  r := 0;
}
