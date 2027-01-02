// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

type Same<X> = X
type Array<X, Y> = array<Y>

method Negative() returns (r: int)
  ensures r == -1
{
  r := -1;
}

method Synonym(a: Array<int, nat>)
  requires a.Length > 0
  modifies a
  ensures false
{
  a[0] := Negative();
  assert a[0] >= 0;
}
