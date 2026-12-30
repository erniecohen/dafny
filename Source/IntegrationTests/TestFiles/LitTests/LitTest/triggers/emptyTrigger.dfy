// RUN: ! %verify "%s" > "%t"
// RUN: ! %run "%s" >> "%t"
// RUN: ! %verify --manual-triggers "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

method M() {
  assert exists z :: z <= 3;
  assert exists z {:trigger} :: z <= 3;
  assert true;
}

method Assign(a: array<int>)
  modifies a
{
  forall i {:trigger} | 1 <= i < a.Length {
    a[i - 1] := 0;
  }
  assert a.Length > 1 ==> a[0] == 0;
}

iterator Iter() {
  assert forall z: int {:trigger} :: z <= z + 1; // Dafny selects no triggers in the bodies of iterators
}

method Matrix(m: array2<int>)
  modifies m
{
  forall i {:trigger} | 0 <= i < m.Length0 && 0 < m.Length1 {
    m[i, 0] := 0;
  }
}

type Subset = x: int | forall z: int {:trigger} :: z <= z + x * x witness 1

ghost const c: bool := forall z: int {:trigger} :: z <= z + 1
