// RUN: %exits-with 4 %verify --referrers --type-system-refresh --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --referrers --type-system-refresh --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/771: both backends give the same report.

// (a) A conditional whose guard is a variable and whose branch starts with a parenthesis. B3 used to read
// the guard as a call and reject the program, with an empty tool error.
method Conditional(c: bool, x: int) {
  assert (if c then x + 1 else x) >= x;
}

method ConditionalControl(c: bool, x: int) {
  assert (if c then x + 1 else x) > x; // fails: c may be false
}

class Cell {
  var x: int
  var y: int
}

method Locations(t1: Cell, t2: Cell, b: bool) {
  ghost var m: (object, field) := if b then t1`x else t2`x;
  assert m.0 == (if b then t1 else t2);
  assert m == (if b then t1 else t2)`x;
}

method LocationsControl(t1: Cell, t2: Cell, b: bool) {
  ghost var m: (object, field) := if b then t1`x else t2`x;
  assert m == t1`x; // fails: b may be false, and t2 may differ from t1
}

// (b) Distinct fields are distinct: B3 used to drop the distinctness of unique constants.
method Fields(t: Cell) {
  assert t`x != t`y;
}

method FieldsControl(t1: Cell, t2: Cell) {
  assert t1`x != t2`x; // fails: t1 and t2 may be the same object
}

class Frame {
  var x: int
  var y: int
  var z: int

  method Writes()
    modifies {`x, `z}
  {
    x := x + 1;
  }

  method Caller()
    modifies this
  {
    Writes();
    assert old(y) == y;
  }

  method CallerControl()
    modifies this
  {
    Writes();
    assert old(x) == x; // fails: Writes may change x
  }
}
