// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/932): in C#, equal collections that were created at unrelated
// element types were different after a conversion to a common type. Every value printed is asserted first.

trait T1 extends object {}
trait T2 extends object {}
class C extends T1, T2 { constructor () {} }

method Empty() {
  var s1: seq<T1> := [];
  var s2: seq<T2> := [];
  var o1: seq<object> := s1;
  var o2: seq<object> := s2;
  assert o1 == o2;
  print o1 == o2, "\n";
  var t1: set<T1> := {};
  var t2: set<T2> := {};
  var p1: set<object> := t1;
  var p2: set<object> := t2;
  assert p1 == p2 && |{p1, p2}| == 1;
  print p1 == p2, " ", |{p1, p2}|, "\n";
  var m1: map<int, T1> := map[];
  var m2: map<int, T2> := map[];
  var n1: map<int, object> := m1;
  var n2: map<int, object> := m2;
  assert n1 == n2;
  print n1 == n2, "\n";
  var u1: multiset<T1> := multiset{};
  var u2: multiset<T2> := multiset{};
  var v1: multiset<object> := u1;
  var v2: multiset<object> := u2;
  assert v1 == v2;
  print v1 == v2, "\n";
}

method NonEmpty() {
  var c := new C();
  var d := new C();
  var x1: T1, x2: T2 := c, c;
  var y1: T1, y2: T2 := d, d;
  var n1: T1?, n2: T2? := null, null;

  var s1: seq<T1?> := [x1, n1];
  var s2: seq<T2?> := [x2, n2];
  var s3: seq<T2?> := [x2, y2];
  var o1: seq<object?>, o2: seq<object?>, o3: seq<object?> := s1, s2, s3;
  assert o1[0] == o2[0] && o1[1] == o2[1] && o1[1] != o3[1];
  assert o1 == o2 && o1 != o3;
  print o1 == o2, " ", o1 == o3, "\n";

  var t1: set<T1?> := {x1, n1};
  var t2: set<T2?> := {n2, x2};
  var t3: set<T2?> := {x2, y2};
  var p1: set<object?>, p2: set<object?>, p3: set<object?> := t1, t2, t3;
  assert c in p1 && c in p2 && d in p3 && d !in p1 && null in p1 && null in p2;
  assert p1 == p2 && p1 != p3;
  assert |{p1, p2}| == 1;
  print p1 == p2, " ", p1 == p3, " ", |{p1, p2}|, "\n";

  var u1: multiset<T1?> := multiset{x1, x1, n1};
  var u2: multiset<T2?> := multiset{x2, n2, x2};
  var u3: multiset<T2?> := multiset{x2, n2, n2};
  var v1: multiset<object?>, v2: multiset<object?>, v3: multiset<object?> := u1, u2, u3;
  assert v1[c] == 2 && v2[c] == 2 && v3[c] == 1 && v1[null] == 1 && v2[null] == 1;
  assert v1 == v2 && v1 != v3;
  assert |{v1, v2}| == 1;
  print v1 == v2, " ", v1 == v3, " ", |{v1, v2}|, "\n";
}

method Maps() {
  var c := new C();
  var d := new C();
  var x1: T1, x2: T2 := c, c;
  var y2: T2 := d;

  // the values have unrelated types
  var a1: map<int, T1> := map[1 := x1];
  var a2: map<int, T2> := map[1 := x2];
  var a3: map<int, T2> := map[1 := y2];
  var b1: map<int, object>, b2: map<int, object>, b3: map<int, object> := a1, a2, a3;
  assert b1[1] == b2[1] && b1[1] != b3[1];
  assert b1 == b2 && b1 != b3 && |{b1, b2}| == 1;
  print b1 == b2, " ", b1 == b3, " ", |{b1, b2}|, "\n";

  // the keys have unrelated types
  var e1: map<T1, int> := map[x1 := 1];
  var e2: map<T2, int> := map[x2 := 1];
  var e3: map<T2, int> := map[x2 := 2];
  var f1: map<object, int>, f2: map<object, int>, f3: map<object, int> := e1, e2, e3;
  assert c in f1 && c in f2 && c in f3 && f1[c] == 1 && f2[c] == 1 && f3[c] == 2;
  assert f1 == f2 && f1 != f3 && |{f1, f2}| == 1;
  print f1 == f2, " ", f1 == f3, " ", |{f1, f2}|, "\n";

  // both have
  var g1: map<T1, T1> := map[x1 := x1];
  var g2: map<T2, T2> := map[x2 := x2];
  var h1: map<object, object>, h2: map<object, object> := g1, g2;
  assert c in h1 && c in h2 && h1[c] == h2[c];
  assert h1 == h2 && |{h1, h2}| == 1;
  print h1 == h2, " ", |{h1, h2}|, "\n";
}

// Collections in collections: a lookup must find an element whose own element type is unrelated
method Nested() {
  var c := new C();
  var x1: T1, x2: T2 := c, c;
  var s1: seq<T1> := [x1];
  var s2: seq<T2> := [x2];
  var o1: seq<object>, o2: seq<object> := s1, s2;
  assert o1 == o2;

  var t1: set<seq<T1>> := {s1};
  var t2: set<seq<T2>> := {s2};
  var p1: set<seq<object>>, p2: set<seq<object>> := t1, t2;
  assert o1 in p1 && o1 in p2 && [] !in p2;
  assert p1 == p2;
  print o1 in p2, " ", [] in p2, " ", p1 == p2, "\n";

  var q2: seq<seq<object>> := [s2];
  assert q2[0] == o1;
  assert o1 in q2;
  print o1 in q2, "\n";

  var u2: multiset<seq<T2>> := multiset{s2, s2};
  var v2: multiset<seq<object>> := u2;
  assert v2[o1] == 2;
  print v2[o1], "\n";

  var m2: map<seq<T2>, int> := map[s2 := 3];
  var n2: map<seq<object>, int> := m2;
  assert o1 in n2 && n2[o1] == 3;
  print o1 in n2, " ", n2[o1], "\n";
}

method Main() {
  Empty();
  NonEmpty();
  Maps();
  Nested();
}
