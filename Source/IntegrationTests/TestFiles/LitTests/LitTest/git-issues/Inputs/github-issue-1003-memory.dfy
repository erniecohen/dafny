// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1003).
// The same with a function that reads the heap.

class Ref { ghost var o: object? constructor () { } }
iterator It(ghost f: () ~> bool) yields (x: int) { }
method Main() ensures false {
  var r := new Ref();
  ghost var knot := () reads * => r.o is It && (r.o as It).f.requires() && !(r.o as It).f();
  var it := new It(knot);
  r.o := it;
  assert knot() == !knot();
}
