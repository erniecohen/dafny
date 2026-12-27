// RUN: %exits-with 2 %resolve --type-system-refresh --general-traits=datatype --general-newtypes "%s" > "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-traits=datatype --allow-warnings --legacy-unchecked-function-stores "%S/Inputs/github-issue-1001-constant.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh --general-traits=datatype "%S/Inputs/github-issue-1001-constant.dfy" >> "%t"
// RUN: %exits-with 0 %verify --type-system-refresh --general-traits=datatype --allow-warnings --legacy-unchecked-function-stores "%S/Inputs/github-issue-1001-memory.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh --general-traits=datatype "%S/Inputs/github-issue-1001-memory.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1001): a value of a trait type may be a datatype
// value that holds a function, so to store it is to store the function.

module Rejected {
  trait Parent {}
  trait Reads extends Parent {}
  datatype Reader extends Reads = Reader(f: () ~> bool)
  method Memory(a: array<Reads>, t: Reads) requires a.Length == 1 modifies a { a[0] := t; }
  method Grandparent(a: array<Parent>, t: Parent) requires a.Length == 1 modifies a { a[0] := t; }

  trait Applies {}
  datatype Function extends Applies = Function(f: object -> int)
  class Constant {
    const t: Applies
    constructor (t: Applies) { this.t := t; }
  }

  // The type argument of the trait is the type argument of the datatype
  trait Generic<T> {}
  datatype Pack<T> extends Generic<T> = Pack(t: T)
  method Argument(a: array<Generic<Reads>>, g: Generic<Reads>) requires a.Length == 1 modifies a { a[0] := g; }

  // A trait left of the arrow, whose implementer has a constant that leads back
  trait Shape {}
  class Holder<!T> {
    const t: T
    constructor (t: T) { this.t := t; }
  }
  class Square extends Shape {
    const h: Holder?<Shape -> int>
  }
}

module Accepted {
  trait Shape { function Area(): int }
  datatype Square extends Shape = Square(side: int) { function Area(): int { side } }
  datatype Scaled extends Shape = Scaled(s: Shape, f: int -> int) { function Area(): int { f(s.Area()) } }
  class Mutable extends Shape {
    var f: int -> int
    constructor () { f := x => x; }
    function Area(): int { 0 }
  }
  class Canvas {
    const s: Shape
    var m: Shape
    constructor (s: Shape) { this.s := s; this.m := s; }
  }
  // The trait says what the type argument of the datatype is
  trait Generic<T> {}
  datatype Pack<T> extends Generic<T> = Pack(t: T)
  method Upcast(a: array<Generic<int>>, g: Generic<int>, f: () ~> bool) requires a.Length == 1 modifies a {
    a[0] := g;
    var p := Pack(f);
  }
  class Holder<!T> {
    const t: T
    constructor (t: T) { this.t := t; }
  }
  method LeftOfArrow(f: Shape -> int) { var h := new Holder(f); }
}
