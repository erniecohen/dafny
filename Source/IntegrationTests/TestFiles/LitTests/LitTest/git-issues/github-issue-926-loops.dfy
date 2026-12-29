// RUN: %verify "%s" > "%t"
// RUN: %run --no-verify --target cs "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny translate cs --no-verify --output "%t.d/out.cs" "%s"
// RUN: %OutputCheck --file-to-check "%t.d/out.cs" "%S/Inputs/github-issue-926-loops.check"

// Control for https://github.com/erniecohen/dafny/issues/926: a forall statement still runs as a plain loop, without
// temporary storage ("_ingredients"), if the functions it calls cannot read what it writes.

function Twice(i: int): int {
  2 * i
}

function NoReads(i: int): int
  reads {}
{
  i + 1
}

class Source {
  var base: int
  var data: seq<int>
  constructor ()
    ensures base == 5 && data == [7, 8]
  {
    base, data := 5, [7, 8];
  }
  function Get(i: int): int
    reads this
  {
    base + i
  }
  function Data(i: int): int
    requires 0 <= i < |data|
    reads this`data
  {
    data[i]
  }
}

class Cell {
  var value: int
  constructor () {}
  function FromMatrix(m: array2<int>): int
    requires m.Length0 == m.Length1 == 1
    reads m
  {
    m[0, 0]
  }
}

method Main() {
  var s := new Source();
  var a := new int[2];
  forall i | 0 <= i < 2 {
    a[i] := Twice(i) + NoReads(i);
  }
  assert a[..] == [1, 4];
  print a[..], "\n";

  // "s" is not an array
  forall i | 0 <= i < 2 {
    a[i] := s.Get(i);
  }
  assert a[..] == [5, 6];
  print a[..], "\n";

  // a matrix is not an array with one dimension, and has no field "value"
  var m := new int[1, 1]((_, _) => 9);
  var c := new Cell();
  forall i | 0 <= i < 2 {
    a[i] := c.FromMatrix(m);
  }
  assert a[..] == [9, 9];
  print a[..], "\n";
  forall x: Cell | x in {c} {
    x.value := x.FromMatrix(m);
  }
  assert c.value == 9;
  print c.value, "\n";

  // the function reads another field
  forall x: Source | x in {s} {
    x.base := x.Data(1);
  }
  assert s.base == 8;
  print s.base, "\n";
}
