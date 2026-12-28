// Used by github-issue-1045.dfy. A refining module may still give an inherited local variable a value, make an inherited
// field ghost, assign to variables and fields that are new, and give a value to an inherited assignment without one.
module Base {
  method Value() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  method Later() returns (r: int) ensures r == 1 { var x: int; x := 5; x :| x == 1; r := x; }
  method New() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
  class Cell {
    var f: int
    var h: int
    constructor () ensures f == 1 && h == 1 { f := 1; h := 1; }
    method Field() modifies this ensures f == 1 && h == 1 { f := 1; h := 1; }
  }
}
module Refining refines Base {
  method Value() returns (r: int) {
    var x := 1;
    ...;
  }
  method Later() returns (r: int) {
    var x := 0;
    ...;
    x := 1; // takes the place of the inherited assignment
    ...;
  }
  method New() returns (r: int) {
    var x := 1;
    var y := 5;
    y := 6;
    while y < 8 { y := y + 1; }
    { var x := 7; x := y; print x, "\n"; } // another variable x
    ...;
  }
  class Cell ... {
    ghost var f: int
    ghost var g: int
    method Field() {
      ...;
      g := 2;
    }
  }
}
module Again refines Refining {
  method Value() returns (r: int) {
    ...;
    var z := 3;
    z := 4;
  }
}
module Other {
  method Set() { }
}
module Importing refines Other {
  import Refining
  method Set() {
    var c := new Refining.Cell();
    c.f := 3; // a field of a module that Importing does not refine
    print c.h, "\n";
  }
}
method Main() {
  var a := Again.Value();
  var b := Again.Later();
  var c := Again.New();
  assert a == b == c == 1;
  var d := new Again.Cell();
  d.Field();
  Importing.Set();
  print a, b, c, d.h, "\n";
}
