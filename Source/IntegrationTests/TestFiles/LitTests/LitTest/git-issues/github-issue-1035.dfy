// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"

// https://github.com/erniecohen/dafny/issues/1035: the operands of a set, multiset, map or sequence operator may have
// different element types, one of which is a supertype of the other. For "-" of a map with a set of keys of a supertype,
// C# and Java rejected the generated code. For datatypes and tuples with variant type arguments, whose Java types do not
// vary, Java rejected the code of most operators and updates.

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
method Main() {
  var a := new A(); var b := new B();
  Sets(a, b); Sets2(a, b); Multisets(a, b); Maps(a, b); Seqs(a, b); Nullable(a, b);
}
method Sets(a: A, b: B) {
  var s: set<A> := {a}; var t: set<P> := s; var u: set<P> := {a, b};
  print t == u, " ", s == u, " ", u == s, " ", s != u, " ", s <= u, " ", u <= s, " ", s < u, " ", u < s, " ", u >= s, " ", u > s, "\n";
  print s !! u, " ", u !! s, " ", t !! u, " ", t !! {b}, "\n";
  print |s + u|, " ", |u + s|, " ", |s * u|, " ", |u * s|, " ", |u - s|, " ", |t - {a}|, " ", |t - {b}|, "\n";
}
method Sets2(a: A, b: B) {
  var s: set<A> := {a}; var u: set<P> := {a, b}; var p: P := b;
  print a in u, " ", p in s, " ", p !in s, " ", b in u, " ", a in s, "\n";
  var x: set<P> := s + {b}; var y: set<P> := {b} + s; print |x|, |y|, "\n";
  print {a} == u, " ", {a} <= u, " ", u - {b} == s, " ", s == u - {b}, "\n";
}
method Multisets(a: A, b: B) {
  var s: multiset<A> := multiset{a, a}; var t: multiset<P> := s; var u: multiset<P> := multiset{a, b, a}; var p: P := b;
  print t == u, " ", s == u, " ", u == s, " ", s <= u, " ", u <= s, " ", s < u, " ", u > s, " ", s !! u, " ", u !! s, "\n";
  print |s + u|, " ", |u + s|, " ", |s * u|, " ", |u * s|, " ", |u - s|, " ", |t - multiset{a}|, "\n";
  print a in u, " ", p in s, " ", p !in s, " ", u[a], " ", t[a], " ", |t[b := 3]|, " ", |t[a := 0]|, "\n";
}
method Maps(a: A, b: B) {
  var m: map<A, A> := map[a := a]; var t: map<P, P> := m; var u: map<P, P> := map[a := a, b := b]; var p: P := b;
  var ks: set<A> := {a}; var kp: set<P> := {a, b};
  print t == u, " ", m == u, " ", u == m, " ", m != u, "\n";
  print |m - ks|, " ", |m - kp|, " ", |u - kp|, " ", |m - {p}|, "\n";
  print |t + u|, " ", |u + t|, " ", |t + map[b := a]|, " ", |t[b := b]|, " ", t[a] == a, "\n";
  var x: map<P, P> := m + u; var y: map<P, P> := u + m; print |x|, |y|, "\n";
  print a in u, " ", p in m, " ", p !in m, " ", p in t, " ", |u.Keys - m.Keys|, " ", |u.Values * t.Values|, " ", |u.Items|, " ", |u.Items * t.Items|, "\n";
}
method Seqs(a: A, b: B) {
  var s: seq<A> := [a, a]; var t: seq<P> := s; var u: seq<P> := [a, a, b]; var p: P := b;
  print t == u, " ", s == u, " ", u == s, " ", s <= u, " ", s < u, " ", u <= s, " ", p in s, " ", a in u, " ", p !in t, "\n";
  print |s + u|, " ", |u + s|, " ", |t + [b]|, " ", |t[0 := b]|, " ", multiset(t) == multiset(u), "\n";
}
method Nullable(a: A, b: B) {
  var s: set<A> := {a}; var sn: set<A?> := {null, a}; var m: map<A, int> := map[a := 1]; var mn: map<A?, int> := map[null := 1, a := 2];
  var n: A? := null; var pn: P? := null;
  print |mn - {null}|, " ", |mn - {null, a}|, " ", |mn - {a}|, " ", |m - {null}|, " ", |mn - sn|, " ", |mn - s|, " ", |m - sn|, " ", |mn - {pn}|, "\n";
  print |sn - {null}|, " ", |s - {null}|, " ", s !! {null}, " ", {null} !! sn, " ", |sn * {null}|, " ", {null} <= sn, " ", {null} < sn, " ", {null} == sn, " ", sn == {null}, "\n";
  print null in sn, " ", null in mn, " ", n in s, " ", pn in sn, " ", mn[null], " ", mn[n], " ", |mn[null := 3]|, "\n";
  var ms := multiset{null, null, a}; print |ms - multiset{null}|, " ", ms !! multiset{null}, " ", multiset{null} <= ms, " ", ms[null], "\n";
  var sq: seq<A?> := [null, a]; print null in sq, " ", |sq + [null]|, " ", [null] <= sq, "\n";
}
