// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// If the range of a forall statement needed statements in the Python code, as "var" and "match" expressions do, then
// those statements were lost, and the program stopped with a NameError. Every value printed is asserted first.

datatype Option = None | Some(value: int)

class Cell { var x: int }

method Main() {
  var a := new int[6](i => 0);
  forall i | 0 <= i < 6 && (var k := i * 2; k < 8) { a[i] := i + 1; }
  assert a[..] == [1, 2, 3, 4, 0, 0];
  print a[..], "\n";

  // the range has a bound with a "var" expression, and uses a local variable that has changed
  var n := 3;
  n := n + 1;
  forall i | 0 <= i < (var m := n - 2; m + 1) { a[i] := n; }
  assert a[..] == [4, 4, 4, 4, 0, 0];
  print a[..], "\n";

  // a match expression, and a right-hand side that reads what the statement writes
  var o := Some(4);
  forall i | 0 <= i < 5 && (match o case None => false case Some(v) => i < v) { a[i] := a[i + 1] + i; }
  assert a[..] == [4, 5, 6, 3, 0, 0];
  print a[..], "\n";

  // two bound variables
  var b := new int[2, 3]((i, j) => 0);
  forall i, j | 0 <= i < 2 && 0 <= j < 3 && (var d := j - i; d >= 1) { b[i, j] := 10 * i + j; }
  assert b[0, 0] == 0 && b[0, 1] == 1 && b[0, 2] == 2 && b[1, 0] == 0 && b[1, 1] == 0 && b[1, 2] == 12;
  print b[0, 0], " ", b[0, 1], " ", b[0, 2], " ", b[1, 0], " ", b[1, 1], " ", b[1, 2], "\n";

  // fields of objects, in a loop
  var c, d := new Cell, new Cell;
  c.x, d.x := 1, 2;
  var r := 0;
  while r < 2
    invariant 0 <= r <= 2
    invariant c.x == 1 + (if r >= 1 then 10 else 0) && d.x == 2 + (if r >= 2 then 10 else 0)
  {
    forall e: Cell | e in {c, d} && (var y := e.x; y == r + 1) { e.x := e.x + 10; }
    r := r + 1;
  }
  assert c.x == 11 && d.x == 12;
  print c.x, " ", d.x, "\n";
}
