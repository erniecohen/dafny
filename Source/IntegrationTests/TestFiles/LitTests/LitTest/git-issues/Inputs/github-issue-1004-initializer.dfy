// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1004).
// The initializer of the array stores the function.

datatype Pack = Pack(ghost f: () ~> bool)
class Ref {
  var o: object?
  constructor () { }
}
method Main() ensures false {
  var r := new Ref();
  var knot := Pack(() reads * =>
    r.o is array<Pack> && (var a := r.o as array<Pack>; a.Length == 1 && a[0].f.requires() && !a[0].f()));
  var a := new Pack[1](_ => knot);
  var o: object := a;
  r.o := o;
  assert a[0] == knot;
  assert knot.f() == !knot.f();
}
