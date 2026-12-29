// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1004-initializer.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1004-initializer.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1004-display.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1004-display.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1004): the initializer of a new array stores
// values in the array, but the checks saw only assignments.

module Rejected {
  datatype Pack = Pack(f: () ~> bool)
  method Initializer(f: () ~> bool) { var a := new (() ~> bool)[2](i => f); }
  method NamedInitializer(f: nat -> Pack) { var a := new Pack[2](f); }
  method Matrix(p: Pack) { var a := new Pack[2, 2]((i, j) => p); }
  method Display(p: Pack, q: Pack) { var a := new Pack[] [p, q]; }
}

module Accepted {
  datatype Pack = Pack(f: int -> bool, g: int --> object)
  class Cell { var x: int }
  method Initializer(p: Pack, cell: Cell) {
    var a := new Pack[2](i => p);
    var b := new (int -> int)[2](i => x => x + i);
    var c := new (int ~> int)[2](i => (x: int) => x + i); // the values do not read the heap
    var d := new int[2](i reads cell => cell.x); // the initializer reads the heap, but its values do not
    var e := new (Pack -> object)[] [_ => cell];
  }
  method Generic<T>(n: nat, f: nat -> T) returns (a: array<T>) { a := new T[n](f); }
  method Client(p: Pack) { var a := Generic(2, i => p); var b := Generic(2, i => x => x + i); }
}
