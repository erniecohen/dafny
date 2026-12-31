// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// Negative controls for https://github.com/erniecohen/dafny/issues/1047

module M {
  export Opaque provides T
  export reveals T
  type T<X> = X
}

module Library {
  import M`Opaque
  datatype D = D(x: M.T<int>)
  type Subset = s: seq<M.T<int>> | true
  method Me(a: M.T<int>) returns (b: M.T<int>) { b := a; }
}

module SeesOpaqueExport {
  import M = M`Opaque
  import Library
  method P(d: Library.D, s: Library.Subset) {
    var y: int := d.x; // error: M.T is opaque
    var t: seq<int> := s; // error: M.T is opaque
  }
  method Q() {
    var r := Library.Me(3); // error: M.T is opaque
  }
  method R() {
    var e := Library.D(3); // error: M.T is opaque
  }
}

module SeesNothing {
  import Library
  method P(d: Library.D) {
    var y: int := d.x; // error: M.T is opaque
    match d
    case D(3) => // error: M.T is opaque
    case _ =>
  }
}

module WrongType {
  import M
  import Library
  method P(d: Library.D) {
    var y: bool := d.x; // error: d.x is an int
    var e := Library.D(true); // error: int expected
  }
  method Q() {
    var r: bool := Library.Me(3); // error: the result is an int
  }
}
