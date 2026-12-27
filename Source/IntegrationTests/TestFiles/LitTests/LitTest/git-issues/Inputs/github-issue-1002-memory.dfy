// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1002).
// The same with a function that reads the heap.

class Holder<T> {
  ghost const f: T
  ghost constructor (f: T) ensures this.f == f { this.f := f; }
}
class Ref {
  ghost var o: object?
  constructor () { }
}
type F = () ~> bool
method Main() ensures false {
  var r := new Ref();
  ghost var knot := () reads * =>
    r.o is Holder<F> && (r.o as Holder<F>).f.requires() && !(r.o as Holder<F>).f();
  ghost var h: object := new Holder<F>(knot);
  r.o := h;
  assert knot() == !knot();
}
