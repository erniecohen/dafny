// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"

// https://github.com/erniecohen/dafny/issues/1035, for datatypes, tuples and collections with variant type arguments. See
// github-issue-1035.dfy.

// datatypes with a variant type argument
trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
datatype D<+X> = D(x: X) | N
method Main() {
  var a := new A(); var b := new B();
  Sets(a, b); Multisets(a, b); Maps(a, b); Seqs(a, b); Tuples(a, b); Nested(a, b);
}
method Sets(a: A, b: B) {
  var e: D<P> := D(a); var s: set<D<A>> := {D(a), N}; var t: set<D<P>> := s; var u: set<D<P>> := {e, N, D(b)}; var f: D<A> := D(a);
  print t - {D(a)} == {N}, " ", t - {D(b)} == t, " ", t == u, " ", s == u, " ", u == s, " ", s != u, " ", s <= u, " ", u <= s, " ", s < u, " ", u > s, "\n";
  print s !! u, " ", u !! s, " ", t !! {D(b)}, " ", t !! {D(a)}, " ", {D(a)} !! t, "\n";
  print |s + u|, " ", |u + s|, " ", |s * u|, " ", |u * s|, " ", |u - s|, " ", |t + {D(a)}|, " ", |t * {D(a)}|, "\n";
  print e in s, " ", f in u, " ", D(a) in t, " ", D(b) !in t, " ", {D(a)} <= t, " ", {D(a)} < t, "\n";
  var x: set<D<P>> := s + {D(b)}; print |x|, "\n";
}
method Multisets(a: A, b: B) {
  var e: D<P> := D(a); var s: multiset<D<A>> := multiset{D(a), N}; var t: multiset<D<P>> := s; var u: multiset<D<P>> := multiset{e, N, D(b)}; var f: D<A> := D(a);
  print t - multiset{D(a)} == multiset{N}, " ", t == u, " ", s == u, " ", s <= u, " ", s < u, " ", s !! u, " ", u !! s, " ", multiset{D(a)} <= t, "\n";
  print |s + u|, " ", |u + s|, " ", |s * u|, " ", |u - s|, " ", |t + multiset{D(a)}|, " ", |t * multiset{D(a)}|, "\n";
  print e in s, " ", f in u, " ", u[f], " ", t[D(a)], " ", |t[D(b) := 3]|, " ", |t[f := 3]|, "\n";
}
method Maps(a: A, b: B) {
  var e: D<P> := D(a); var m: map<D<A>, D<A>> := map[D(a) := N]; var t: map<D<P>, D<P>> := m; var u: map<D<P>, D<P>> := map[e := N, D(b) := N]; var f: D<A> := D(a);
  var ks: set<D<A>> := {D(a)}; var kp: set<D<P>> := {D(a), D(b)};
  print t == u, " ", m == u, " ", u == m, " ", |m - ks|, " ", |m - kp|, " ", |u - kp|, "\n";
  print |t + u|, " ", |u + t|, " ", |t + map[D(b) := D(a)]|, " ", |t[D(b) := D(b)]|, " ", |t[f := f]|, " ", t[D(a)] == N, " ", t[f] == N, "\n";
  var x: map<D<P>, D<P>> := m + u; print |x|, "\n";
  print e in m, " ", f in u, " ", D(a) in t, " ", |u.Keys - m.Keys|, " ", |u.Values * t.Values|, " ", |u.Items * t.Items|, "\n";
}
method Seqs(a: A, b: B) {
  var e: D<P> := D(a); var s: seq<D<A>> := [D(a), N]; var t: seq<D<P>> := s; var u: seq<D<P>> := [e, N, D(b)]; var f: D<A> := D(a);
  print t == u, " ", s == u, " ", u == s, " ", s <= u, " ", s < u, " ", e in s, " ", f in u, " ", D(a) in t, "\n";
  print |s + u|, " ", |u + s|, " ", |t + [D(a)]|, " ", |[D(a)] + t|, " ", |t[0 := D(b)]|, " ", |t[0 := f]|, " ", [D(a)] <= t, "\n";
}
method Tuples(a: A, b: B) {
  var s: set<(A, int)> := {(a, 1)}; var t: set<(P, int)> := s; var u: set<(P, int)> := {(a, 1), (b, 2)};
  print t - {(a, 1)} == {}, " ", s <= u, " ", |u - s|, " ", |s * u|, " ", s !! u, " ", (a, 1) in u, " ", |t + {(a, 1)}|, "\n";
  var q: seq<(P, int)> := [(a, 1)]; var r: seq<(A, int)> := [(a, 1)]; print q == r, " ", |q + r|, " ", |r + q|, "\n";
}
method Nested(a: A, b: B) {
  var s: set<set<A>> := {{a}}; var t: set<set<P>> := s; var u: set<set<P>> := {{a}, {b}};
  print t - {{a}} == {}, " ", s <= u, " ", |u - s|, " ", |s * u|, " ", s !! u, " ", {a} in u, " ", |t + {{a}}|, "\n";
  var m: map<seq<A>, seq<A>> := map[[a] := [a]]; var n: map<seq<P>, seq<P>> := m; print |n + m|, " ", [a] in n, " ", n[[a]] == [a], " ", |n[[b] := [b]]|, "\n";
}
