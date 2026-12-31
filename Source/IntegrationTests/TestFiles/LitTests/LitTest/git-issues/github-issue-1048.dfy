// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=false --general-newtypes=false --general-traits=legacy
// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1048: with the legacy resolver, the type of the elements of [D(a), N] can be
// D<object>, and C# threw an exception when it converted N to D<P>. With the refreshed resolver, the type of
// Cons(a, Nil) can be L<A> although Nil has the type L<P>, and that of the elements of [Both(a, b), Right(a)] can be
// U<A, P> although Right(a) has the type U<P, A>. The C# code did not compile.

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
datatype D<+X> = D(x: X) | N
datatype L<+X> = Cons(h: X, t: L<X>) | Nil
datatype U<+X, +Y> = Both(x: X, y: Y) | Right(y: Y) | Neither

method Main() {
  var a := new A(); var b := new B();
  var s: seq<D<P>> := [D(a), N, D(b)]; print s[0] == D(a), " ", s[1].N?, " ", s[2].x == b, " ", s[2].x == a, "\n";
  var t: set<D<P>> := {D(a), N, D(b)}; print |t|, " ", N in t, " ", D(b) in t, "\n";
  var u: multiset<D<P>> := multiset{D(a), N, N, D(b)}; print u[N], " ", u[D(a)], "\n";
  var m: map<D<P>, D<P>> := map[D(a) := N, N := D(b), D(b) := D(a)]; print m[N] == D(b), " ", m[D(a)].N?, "\n";
  var n: seq<D<D<P>>> := [D(D(a)), D(N), N, D(D(b))]; print n[1].x.N?, " ", n[3].x.x == b, " ", n[2].N?, "\n";
  var v: seq<U<P, P>> := [Both(a, b), Right(a), Neither, Right(b)]; print v[1].y == a, " ", v[2].Neither?, " ", v[3].y == b, "\n";
  var w: map<int, U<P, P>> := map[1 := Both(a, b), 2 := Right(a), 3 := Neither]; print w[2].y == a, " ", w[3].Neither?, "\n";
  var x: set<U<P, P>> := {Right(b), Both(b, a), Neither}; print |x|, " ", Neither in x, " ", Both(b, a) in x, "\n";
  var y: seq<U<P, P>> := [Both(a, b)] + [Right(a)]; print y[1].y == a, " ", |{Both(a, b)} + {Right(a), Neither}|, " ";
  var z: map<int, U<P, P>> := map[1 := Both(a, b)] + map[2 := Right(a)]; print z[2].y == a, " ", z[1].y == b, "\n";
  var l: seq<L<P>> := [Cons(a, Nil), Nil, Cons(b, Cons(a, Nil))];
  print l[0].t.Nil?, " ", l[1].Nil?, " ", l[2].h == b, " ", l[2].t.h == a, " ", l[2].t.t == Nil, "\n";
}
