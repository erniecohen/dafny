// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1003-constant.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1003-constant.dfy" >> "%t"
// RUN: %exits-with 0 %verify --legacy-unchecked-function-stores "%S/Inputs/github-issue-1003-memory.dfy" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-1003-memory.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1003): the constructor of an iterator stores
// the in-parameters in constant fields, without an assignment that the checks could see.

module Rejected {
  datatype Pack = Pack(f: () ~> bool)
  iterator Reads(n: int, f: () ~> bool) { }
  iterator Reaches(f: object -> int) { }
  iterator Itself(f: Itself -> int) { }
  iterator Yields() yields (p: seq<Pack>) { }
}

module RejectedInstantiation {
  iterator Generic<!T>(t: T) { }
  method Reads(f: () ~> bool) { var i := new Generic(f); }
  method Reaches(f: object -> int) { var i := new Generic(f); }
}

module Accepted {
  class Cell { var x: int }
  iterator Map<!T, U>(s: seq<T>, f: T -> U, ghost p: T --> bool) yields (us: seq<U>)
    requires forall t <- s :: p.requires(t)
    decreases f, |s|
  {
    for i := 0 to |s| { yield [f(s[i])]; }
  }
  iterator Over(c: Cell, a: array<int>) yields (os: seq<object>) reads c, a { yield [c]; }
  method Client(c: Cell, a: array<int>) {
    var i := new Map([1], (x: int) => x + 1, (x: int) => true);
    var j := new Map([c], (x: Cell) => x, (x: Cell) => true);
    var k := new Over(c, a);
    var l := new Map([x => x + 1], (f: int -> int) => f(0), (f: int -> int) => true);
  }
}
