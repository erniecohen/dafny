// RUN: %testDafnyForEachCompiler --compilers cs,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// As github-issue-1046.dfy, for iterators, which the Java compiler does not support

trait P extends object { }
class A extends P { constructor() { } }
iterator Iter<X(0)>(s: seq<X>) yields (y: X) { var i := 0; while i < |s| { yield s[i]; i := i + 1; } }
iterator Nulls(s: seq<P?>) yields (y: P?) { var i := 0; while i < |s| { y := s[i]; yield; i := i + 1; } }

method Main() {
  var a := new A();
  var it := new Iter<P?>([null, a]);
  var more := it.MoveNext(); if more { print it.y == null, " "; more := it.MoveNext(); if more { print it.y == a, "\n"; } }
  var n := new Nulls([null]); more := n.MoveNext(); if more { print n.y == null, "\n"; }
}
