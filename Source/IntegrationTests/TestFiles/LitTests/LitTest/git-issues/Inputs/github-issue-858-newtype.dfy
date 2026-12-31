// Indices and bounds whose type is a newtype over a bit-vector type

newtype Byte = bv8
newtype Small = b: bv8 | b < 10
newtype Smaller = s: Small | s < 5

function Select(s: seq<int>, i: Byte): int
  requires i as int < |s|
{
  s[i]
}

function Slice(s: seq<int>, i: Byte, j: Small): seq<int>
  requires i as int <= j as int <= |s|
{
  s[i..j]
}

function Update(s: seq<int>, i: Smaller): seq<int>
  requires i as int < |s|
{
  s[i := 7]
}

function ArraySelect(a: array<int>, i: Smaller): int
  requires i as int < a.Length
  reads a
{
  a[i]
}

function ArraySlice(a: array<int>, i: Byte, j: Small): seq<int>
  requires i as int <= j as int <= a.Length
  reads a
{
  a[i..j]
}

method Use(a: array<int>)
  requires a.Length == 4
  modifies a
{
  var s := [10, 11, 12, 13];
  assert Select(s, 2) == 12;
  assert Slice(s, 1, 3) == [11, 12];
  assert Update(s, 1) == [10, 7, 12, 13];
  var i: Byte := 2;
  a[i] := 5;
  assert ArraySelect(a, 2) == 5;
  assert ArraySlice(a, 2, 3) == [5];
  assert Select(s, 2) == 13; // error: it is 12
}

function OutOfRange(s: seq<int>, i: Byte): int {
  s[i] // error: index out of range
}

function OutOfOrder(a: array<int>, i: Byte, j: Byte): seq<int>
  requires j as int <= a.Length
  reads a
{
  a[i..j] // errors: lower bound, and range
}

function NotReadable(a: array<int>, i: Byte): int
  requires i as int < a.Length
{
  a[i] // error: insufficient reads clause
}

// Map keys and multiset elements are not positions, so they keep their type
method Keys(m: map<Byte, int>, t: multiset<Byte>, k: Byte)
  requires m == map[k := 3] && t == multiset{k, k}
{
  assert m[k] == 3;
  assert t[k] == 2;
  assert false; // error
}
