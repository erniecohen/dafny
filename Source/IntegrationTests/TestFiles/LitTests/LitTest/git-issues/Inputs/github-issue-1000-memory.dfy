// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1000).
// The same with a function that reads the heap.

module M {
  export provides T, Wrap, Unwrap
  type T = () ~> bool
  function Wrap(f: () ~> bool): (t: T) ensures Unwrap(t) == f { f }
  function Unwrap(t: T): () ~> bool { t }
}
module N {
  import opened M
  class Ref {
    ghost var t: T
    constructor (ghost t: T) { this.t := t; }
  }
  method Main() ensures false {
    var r := new Ref(Wrap(() => true));
    ghost var knot := () reads * => Unwrap(r.t).requires() && !Unwrap(r.t)();
    r.t := Wrap(knot);
    assert knot() == !knot();
  }
}
