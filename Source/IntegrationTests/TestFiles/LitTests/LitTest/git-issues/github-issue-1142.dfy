// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --boogie:/loopUnroll:3

// If Boogie unrolls loops, the copies of a loop body share the local variables that the verifier generates. Each copy
// must give them new values. Otherwise the second iteration would seem to be unreachable wherever such a variable
// has another value than in the first one, and the "assert false" after the loop would verify.

datatype Option<T> = None | Some(value: T)

method MatchStatement() {
  var i := 0;
  while i < 2 {
    match Some(i) {
      case Some(z) => assert z == i;
      case None =>
    }
    i := i + 1;
  }
  assert false; // error
}

method MatchExpression() {
  var i := 0;
  while i < 2 {
    var y := match Some(i) case Some(z) => z case None => 5;
    assert y == i;
    i := i + 1;
  }
  assert false; // error
}

method LetExpression() {
  var i := 0;
  while i < 2 {
    var y := var z := i; z;
    assert y == i;
    i := i + 1;
  }
  assert false; // error
}

method VariablePattern() {
  var i := 0;
  while i < 2 {
    var (y, z) := (i, i + 1);
    assert y + 1 == z;
    i := i + 1;
  }
  assert false; // error
}

class Cell { }

// The assignment in the first iteration is to another variable than the use in the second one.
method Assigned() {
  var i := 0;
  while i < 2 {
    var c: Cell;
    if i == 1 {
      var d := c; // error: c is not assigned
    }
    c := new Cell;
    i := i + 1;
  }
}

method Correct() {
  var i, sum := 0, 0;
  while i < 2 {
    var c: Cell;
    var (y, z) := (i, match Some(i) case Some(z) => z case None => 5);
    match Some(y) {
      case Some(x) => sum := sum + (var w := x + z; w);
      case None => assert false;
    }
    c := new Cell;
    var d := c;
    i := i + 1;
  }
  assert sum == 2;
}
