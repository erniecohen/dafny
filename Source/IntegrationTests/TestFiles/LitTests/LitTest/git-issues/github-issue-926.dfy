// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/926): a forall statement whose right-hand side, range or
// left-hand side calls a function that reads the heap ran as a loop that read values it had already changed. Every
// value printed is asserted first. github-issue-926-loops.dfy checks which statements still run as a plain loop.

function Mirror(a: array<int>, i: int): int
  requires 0 <= i < a.Length
  reads a
{
  a[a.Length - 1 - i]
}

// The read is in a function that is called by the function that is called
function Mirror2(a: array<int>, i: int): int
  requires 0 <= i < a.Length
  reads {a}
{
  Mirror(a, i)
}

function MirrorObject(o: object, a: array<int>, i: int): int
  requires o == a && 0 <= i < a.Length
  reads o
{
  a[a.Length - 1 - i]
}

predicate Small(a: array<int>, i: int)
  requires 0 <= i <= a.Length
  reads a
{
  0 < i ==> a[i - 1] < 10
}

function Transposed(m: array2<int>, i: int, j: int): int
  requires 0 <= i < m.Length1 && 0 <= j < m.Length0
  reads m
{
  m[j, i]
}

class Node {
  var value: int
  var next: Node?
  constructor (v: int, n: Node?)
    ensures value == v && next == n
  {
    value, next := v, n;
  }
  function NextValue(): int
    reads this, next
  {
    if next == null then 0 else next.value
  }
}

trait HasCount extends object {
  var count: int
  function OtherCount(o: HasCount): int
    reads o
  {
    o.count
  }
}

class Counter extends HasCount {
  constructor (c: int)
    ensures count == c
  {
    count := c;
  }
}

// The field is declared in a class, and the function reads an object of a trait
trait HasTotal extends object {
  function Total(): int
    reads this
}

class Box extends HasTotal {
  var total: int
  constructor (t: int)
    ensures total == t
  {
    total := t;
  }
  function Total(): int
    reads this
  {
    total
  }
}

method Arrays() {
  var a := new int[] [1, 2, 3];
  forall i | 0 <= i < a.Length {
    a[i] := Mirror(a, i);
  }
  assert a[..] == [3, 2, 1];
  print a[..], "\n";

  forall i | 0 <= i < a.Length {
    a[i] := 10 * Mirror2(a, i);
  }
  assert a[..] == [10, 20, 30];
  print a[..], "\n";

  forall i | 0 <= i < a.Length {
    a[i] := MirrorObject(a, a, i);
  }
  assert a[..] == [30, 20, 10];
  print a[..], "\n";
}

method Range() {
  var a := new int[] [1, 2, 3];
  forall i | 0 <= i < a.Length && Small(a, i) {
    a[i] := 10;
  }
  assert a[..] == [10, 10, 10];
  print a[..], "\n";
}

method Matrix() {
  var m := new int[2, 2]((i, j) => if 0 <= i < 2 && 0 <= j < 2 then 2 * i + j else 0);
  assert m[0, 0] == 0 && m[0, 1] == 1 && m[1, 0] == 2 && m[1, 1] == 3;
  forall i, j | 0 <= i < 2 && 0 <= j < 2 {
    m[i, j] := Transposed(m, i, j);
  }
  assert m[0, 0] == 0 && m[0, 1] == 2 && m[1, 0] == 1 && m[1, 1] == 3;
  print m[0, 0], " ", m[0, 1], " ", m[1, 0], " ", m[1, 1], "\n";
}

method Fields() {
  var c := new Node(3, null);
  var b := new Node(2, c);
  var a := new Node(1, b);
  c.next := a;
  var nodes := [a, b, c];
  assert nodes[0] == a && nodes[1] == b && nodes[2] == c;
  forall n: Node | n in nodes {
    n.value := n.NextValue();
  }
  assert a in nodes && b in nodes && c in nodes;
  assert a.value == 2 && b.value == 3 && c.value == 1;
  print a.value, " ", b.value, " ", c.value, "\n";
}

method InheritedFields() {
  var c := new Counter(1);
  var d := new Counter(2);
  var counters := [c, d];
  assert counters[0] == c && counters[1] == d;
  forall i | 0 <= i < 2 {
    counters[i].count := c.OtherCount(counters[1 - i]);
  }
  assert counters[0].count == 2 && counters[1].count == 1;
  print c.count, " ", d.count, "\n";
}

method OverriddenFunctions() {
  var b := new Box(1);
  var c := new Box(2);
  var boxes := [b, c];
  var totals: seq<HasTotal> := [b, c];
  assert boxes[0] == b && boxes[1] == c && b.Total() == 1 && c.Total() == 2;
  forall i | 0 <= i < 2 {
    boxes[i].total := totals[1 - i].Total();
  }
  assert boxes[0].total == 2 && boxes[1].total == 1;
  print b.total, " ", c.total, "\n";
}

method Main() {
  Arrays();
  Range();
  Matrix();
  Fields();
  InheritedFields();
  OverriddenFunctions();
}
