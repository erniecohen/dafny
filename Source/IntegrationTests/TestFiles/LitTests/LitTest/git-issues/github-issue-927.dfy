// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/927): the guard of a while loop that has a "var" or "match"
// expression used the values that the local variables had before the loop. Every value printed is asserted first.

datatype Option = None | Some(value: int)

method CountUp() returns (i: int)
  ensures i == 3
{
  i := 0;
  while var y := i + 1; y + i < 6
    invariant 0 <= i <= 3
    decreases 10 - i
  {
    i := i + 1;
    if i == 5 {
      print "unreachable\n";
      assert false;
      return;
    }
  }
}

method Cases() returns (i: int, j: int)
  ensures i == 3 && j == 2
{
  i, j := 0, 0;
  while
    invariant 0 <= i <= 3 && 0 <= j <= 2
    decreases 5 - i - j
  {
    case var y := i + 1; y + i < 6 =>
      i := i + 1;
    case var y := j; y + 1 < i - j + y && i == 3 =>
      j := j + 1;
      if j == 1 {
        continue;
      }
    case i == 3 && j == 1 =>
      j := 2;
  }
}

method Match(n: nat) returns (r: int)
  ensures r == n
{
  var o, steps := Some(n), 0;
  while match o case None => false case Some(v) => steps < v + steps + (if o.Some? then 1 else 0)
    invariant match o case None => steps == n case Some(v) => 0 <= v && v + steps == n
    decreases match o case None => 0 case Some(v) => v + 1
  {
    if o.value == 0 {
      o := None;
    } else {
      o, steps := Some(o.value - 1), steps + 1;
    }
  }
  r := steps;
}

method Continue() returns (i: int, odd: int)
  ensures i == 6 && odd == 3
{
  i, odd := 0, 0;
  while var y := i; y + i < 12
    invariant 0 <= i <= 6 && odd == i / 2
    decreases 6 - i
  {
    i := i + 1;
    if i % 2 == 1 {
      continue;
    }
    odd := odd + 1;
  }
}

method Nested() returns (sum: int)
  ensures sum == 9
{
  var i := 0;
  sum := 0;
  label Outer: while var y := i; y + i < 10
    invariant 0 <= i <= 2 && sum == 3 * i
    decreases 5 - i
  {
    var j := 0;
    while var z := j; z + i < 3 + i
      invariant 0 <= j <= 3 && sum == 3 * i + j
      decreases 3 - j
    {
      j, sum := j + 1, sum + 1;
    }
    i := i + 1;
    if var k := i; k == i == 3 {
      break Outer;
    } else {
      continue Outer;
    }
  }
}

// The bound of "y" depends on "x", which has a value from before the statement
method SuchThat() returns (x: int, y: int)
  ensures x == 5 && y == 6
{
  x, y := 1, 2;
  assert 6 in (var z := 1; {z + 5});
  x, y :| x in {5} && y in (var z := 1; {z + x});
}

// The guard is evaluated before "c" has a value
class Cell {
  var value: int
  constructor () ensures value == 4 { value := 4; }
}
method Unassigned(b: bool) returns (r: int)
  ensures r == if b then 6 else 0
{
  var c: Cell;
  r := 0;
  if b {
    c := new Cell();
  }
  while b && (var y := 1; c.value + y < 7)
    invariant b ==> 4 <= c.value <= 6
    invariant !b ==> r == 0
    invariant b ==> fresh(c)
    decreases if b then 7 - c.value else 0
  {
    c.value := c.value + 1;
  }
  if b {
    r := c.value;
  }
}

function Sum(n: nat, acc: int): int
  decreases n
{
  if n == 0 then acc else Sum(n - 1, var y := n; y + acc)
}

method Main() {
  var i := CountUp();
  assert i == 3;
  print i, "\n";
  var j;
  i, j := Cases();
  assert i == 3 && j == 2;
  print i, " ", j, "\n";
  i := Match(3);
  assert i == 3;
  print i, "\n";
  i, j := Continue();
  assert i == 6 && j == 3;
  print i, " ", j, "\n";
  i := Nested();
  assert i == 9;
  print i, "\n";
  i, j := SuchThat();
  assert i == 5 && j == 6;
  print i, " ", j, "\n";
  i := Unassigned(false);
  j := Unassigned(true);
  assert i == 0 && j == 6;
  print i, " ", j, "\n";
  assert Sum(3, 0) == 6;
  print Sum(3, 0), "\n";
}
