// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/1022): the default value of a generic subset type can need type descriptors, for
// example to evaluate its witness. Only Java passed them.

datatype List<T(0)> = Nil | Cons(h: T)
type Empty<T(0)> = l: List<T> | l.Nil? witness List<T>.Nil

type NoWitness<A(0), B(0)> = p: seq<(A, B)> | |p| == 0

type OneDescriptor<!A, B(0)> = q: (seq<A>, List<B>) | |q.0| == 0 witness ([], List<B>.Nil)

type NoDescriptor<T> = s: seq<T> | |s| == 0 witness []

class C<T(0)> {
  var e: Empty<T>
  var p: NoWitness<T, bool>
  constructor() { e := *; p := *; }
  method M() returns (r: Empty<T>) { r := Default<Empty<T>>(); }
}

method Default<T(0)>() returns (t: T) {
  t := *;
}

method Main() {
  var e: Empty<int> := *;
  var e' := Default<Empty<int>>();
  print e, " ", e', "\n";
  var p: NoWitness<bool, int> := *;
  var p' := Default<NoWitness<bool, int>>();
  print p, " ", p', "\n";
  var o := Default<OneDescriptor<int, real>>();
  print o, "\n";
  var n := Default<NoDescriptor<int>>();
  print n, "\n";
  var c := new C<nat>();
  var r := c.M();
  print c.e, " ", c.p, " ", r, "\n";
  var a := new Empty<bool>[2];
  print a[1], "\n";
}
