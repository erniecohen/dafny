// Uses of a multiset selection whose index is well-formed

class Cell { var data: int }

function Positive(x: int): int
  requires 0 < x
{
  x
}

function Recursion(m: multiset<int>, x: nat): nat {
  if x == 0 then m[0] else m[Recursion(m, x - 1)]
}

function Guarded(m: multiset<int>, z: int): nat {
  if z != 0 && m[1 / z] == 0 then m[Positive(z * z)] else 0
}

function Reads(m: multiset<int>, c: Cell): nat
  reads c
{
  m[c.data] + m[m[c.data]]
}

function Update(m: multiset<int>, z: int): multiset<int>
  requires z != 0
{
  m[1 / z := m[2 / z]]
}

twostate lemma Old(c: Cell, m: multiset<int>)
  requires old(c.data) != 0
  ensures old(m[1 / c.data]) == m[1 / old(c.data)]
{
}

lemma Absent(m: multiset<int>, x: int)
  requires x !in m
  ensures m[x] == 0
{
}

iterator Iterator(m: multiset<int>, z: int) yields (y: int)
  requires z != 0 && m[1 / z] == 0
  yield ensures y != 0 ==> m[2 / y] <= |m|
{
  y := m[1 / z];
  yield;
}

method Statements(m: multiset<int>, z: int, a: array<int>)
  requires 0 < z
  requires m[1 / z] < a.Length
  modifies a
{
  a[m[1 / z]] := m[Positive(z)];
  var f := (i: int) requires i != 0 => m[1 / i];
  ghost var b := forall i: int | i != 0 :: m[1 / i] == 0;
  assert f(z) == m[1 / z];
}
