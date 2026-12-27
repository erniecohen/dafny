// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1002).
// The function is stored in a constant whose type is a type parameter.

class Holder<T> {
  ghost const f: T
  ghost constructor (f: T) ensures this.f == f { this.f := f; }
}
type F = object -> int
method Main() ensures false {
  ghost var knot: F := (o: object) => if o is Holder<F> then (o as Holder<F>).f(o) + 1 else 0;
  ghost var h := new Holder<F>(knot);
  assert h.f == knot;
  ghost var o: object := h;
  assert o is Holder<F>;
  assert (o as Holder<F>).f == h.f;
  assert (o as Holder<F>).f == knot;
  assert knot(o) == h.f(o) + 1;
  assert knot(h) == knot(h) + 1;
}
