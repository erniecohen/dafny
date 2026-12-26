// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/928): in a call with several results, such as
// "i, a[i] := M();", the left-hand side a[i] was determined with the value that the call had just given to "i". Every
// value printed is asserted first.

method Two() returns (x: int, y: int)
  ensures x == 1 && y == 7
{
  return 1, 7;
}

class Cell {
  var value: int
  const other: Cell?
  constructor (v: int, o: Cell?)
    ensures value == v && other == o
  {
    value, other := v, o;
  }
}

method NewCell() returns (c: Cell, v: int)
  ensures fresh(c) && c.value == 0 && c.other == null && v == 8
{
  c := new Cell(0, null);
  v := 8;
}

method NewArray() returns (a: array<int>, v: int)
  ensures fresh(a) && a[..] == [0, 0] && v == 9
{
  a := new int[2](_ => 0);
  v := 9;
}

// The index is an out-parameter
method Update(a: array<int>) returns (i: int)
  requires a.Length == 2 && a[0] == a[1] == 0
  modifies a
  ensures a[0] == 7 && a[1] == 0 && i == 1
{
  i := 0;
  i, a[i] := Two();
}

datatype Result = Failure(error: string) | Success(value: int) {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result requires Failure? { this }
  function Extract(): int requires Success? { value }
}

method Try() returns (r: Result, y: int)
  ensures r == Success(1) && y == 7
{
  return Success(1), 7;
}

method Elephant(a: array<int>) returns (r: Result)
  requires a.Length == 2 && a[0] == a[1] == 0
  modifies a
  ensures r == Success(1) && a[0] == 7 && a[1] == 0
{
  var i := 0;
  i, a[i] :- Try();
  return Success(i);
}

method Main() {
  var a := new int[2](_ => 0);
  var i := Update(a);
  assert i == 1 && a[..] == [7, 0];
  print i, " ", a[..], "\n";

  // the array is assigned, too
  var b := a;
  a, a[0] := NewArray();
  assert a[..] == [0, 0] && b[..] == [9, 0];
  print a[..], " ", b[..], "\n";

  // an expression over the variable
  i := 0;
  i, a[1 - i] := Two();
  assert i == 1 && a[..] == [0, 7];
  print i, " ", a[..], "\n";

  // the variable comes last
  a[i - 1], i := Two();
  assert i == 7 && a[..] == [1, 7];
  print i, " ", a[..], "\n";

  // a field, and a field of a constant field
  var d := new Cell(2, null);
  var c := new Cell(1, d);
  var e := c;
  c, c.value := NewCell();
  assert c.value == 0 && e.value == 8;
  print c.value, " ", e.value, "\n";
  c := e;
  c, c.other.value := NewCell();
  assert c.value == 0 && e.value == 8 && d.value == 8;
  print c.value, " ", e.value, " ", d.value, "\n";

  // a matrix
  var m := new int[2, 2]((_, _) => 0);
  i := 0;
  i, m[i, i] := Two();
  assert m[0, 0] == 7 && m[1, 1] == 0;
  print m[0, 0], " ", m[1, 1], "\n";

  a := new int[2](_ => 0);
  var r := Elephant(a);
  assert a[..] == [7, 0];
  print a[..], "\n";

  // controls: a multi-assignment, and a call that does not assign the index
  i := 0;
  i, a[i] := 1, 5;
  assert a[..] == [5, 0];
  print a[..], "\n";
  var j;
  j, a[i] := Two();
  assert j == 1 && a[..] == [5, 7];
  print j, " ", a[..], "\n";
}
