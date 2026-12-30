// Proves false under --legacy-unchecked-function-stores (https://github.com/erniecohen/dafny/issues/1003).
// The function is an in-parameter of the iterator, which is a constant field.

iterator It(f: object -> int) yields (x: int) { }
function K(o: object): int { if o is It then (o as It).f(o) + 1 else 0 }
method Main() ensures false {
  var it := new It(K);
  assert it.f == K;
  assert K(it) == it.f(it) + 1;
  print "start\n";
  print K(it), "\n";
}
