// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1000).
// The module that replaces A makes T a function type.

replaceable module A {
  type T
  function Wrap(f: () ~> bool): (t: T) ensures Unwrap(t) == f
  function Unwrap(t: T): () ~> bool
}
module B {
  import X = A
  class Ref {
    ghost var t: X.T
    constructor (ghost t: X.T) ensures this.t == t { this.t := t; }
  }
  method Main() ensures false {
    var r := new Ref(X.Wrap(() => true));
    ghost var knot := () reads * => X.Unwrap(r.t).requires() && !X.Unwrap(r.t)();
    r.t := X.Wrap(knot);
    assert knot() == !knot();
  }
}
module A' replaces A {
  type T = () ~> bool
  function Wrap ... { f }
  function Unwrap ... { t }
}
