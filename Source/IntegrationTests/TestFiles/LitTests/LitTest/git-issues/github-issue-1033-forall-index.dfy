// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-warnings --type-system-refresh=true --general-newtypes=true "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Dafny finds no inverse for the indices below. This used to crash the resolver, also where no bug was in the program.

class C { var x: int }

newtype Small = x: int | -100 <= x < 100

method Odd(a: array<int>)
  requires a.Length == 10
  modifies a
{
  a[0] := 7;
  forall i | 0 <= i < 5 {
    a[2 * i + 1] := i;
  }
  assert a[2 * 3 + 1] == 3;
  assert a[0] == 7;
}

method Wrong(a: array<int>)
  requires a.Length == 10
  modifies a
{
  forall i | 0 <= i < 5 {
    a[2 * i + 1] := i;
  }
  assert a[2 * 3 + 1] == 4; // error
}

method Objects(b: array<C>, a: array<int>)
  requires b.Length == a.Length == 10
  requires forall i, j :: 0 <= i < j < 10 ==> b[i] != b[j]
  modifies a, b[..]
{
  forall i | 0 <= i < 4 {
    b[2 * i + 1].x := 0;
  }
  forall i | 0 <= i < 4 {
    a[if i < 2 then 2 * i + 1 else 2 * i] := 0;
  }
}

method Matrix(m: array2<int>)
  requires m.Length0 == m.Length1 == 10
  modifies m
{
  forall i | 0 <= i < 5 {
    m[2 * i + 1, 0] := i;
  }
  assert m[2 * 3 + 1, 0] == 3;
}

method OtherIndexTypes(a: array<int>, s: set<bv8>, t: set<Small>)
  requires a.Length == 512
  modifies a
{
  forall i | i in s && i < 100 {
    a[2 * i + 1] := 1;
  }
  forall i | i in t && 0 <= i < 40 {
    a[2 * i + 1] := 2;
  }
}

iterator Iter(a: array<int>)
  requires a.Length == 10
  modifies a
{
  forall i | 0 <= i < 5 {
    a[2 * i + 1] := 0;
  }
}

function ByMethod(): int {
  0
} by method {
  var a := new int[10](_ => 0);
  forall i | 0 <= i < 5 {
    a[2 * i + 1] := i;
  }
  return 0;
}

// A trigger that mentions the bound variable, where the index has an inverse

function F(i: int): int { i }

method Trigger(a: array<int>, b: array<C>)
  requires a.Length == b.Length == 10
  requires forall i, j :: 0 <= i < j < 10 ==> b[i] != b[j]
  modifies a, b[..]
{
  forall i {:trigger F(i)} | 0 <= i < 5 {
    a[i + 5] := i;
  }
  assert F(1) == 1;
  assert a[6] == 1;
  forall i {:trigger b[i]} | 0 <= i < 5 {
    b[i].x := i;
  }
  assert b[1].x == 1;
}
