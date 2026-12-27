// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1001).
// The same with a function that reads the heap.

trait G {}
datatype W extends G = W(f: () ~> bool)
class R {
  ghost var g: G
  constructor (ghost g: G) { this.g := g; }
}
method Bad() ensures false {
  var r := new R(W(() => true));
  ghost var knot := () reads * => if r.g is W && (r.g as W).f.requires() then !(r.g as W).f() else false;
  ghost var w := W(knot);
  ghost var g: G := w;
  r.g := g;
  assert r.g is W;
  assert (r.g as W) == w;
  assert (r.g as W).f == knot;
  assert knot.requires();
  assert knot() == !knot();
}
