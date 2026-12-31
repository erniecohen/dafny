// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=full

// https://github.com/erniecohen/dafny/issues/1046: on Go, the null of a trait, of object? and of an array type can be a nil
// interface. A program halted when it read such a null from a collection or a tuple, or gave it to a quantifier.

trait P extends object { method Name() returns (s: string) }
class A extends P { constructor() { } method Name() returns (s: string) { return "A"; } }
class G<X> { var f: X constructor(x: X) { f := x; } method First(s: seq<X>) returns (r: X) requires |s| > 0 { r := s[0]; } }
class Defaults { const c: (P?, object?) constructor() { } }
type Sub = p: P? | true
trait T { function N(): int }
newtype V extends T = x: int | true { function N(): int { this as int } }
function First<X>(t: (X, int)): X { var (x, _) := t; x }
function Get<X>(s: seq<X>, i: nat): X requires i < |s| { s[i] }

method Elements(a: A) {
  var s: seq<P?> := [null, a];
  var p: P? := s[0]; print p == null, " ", s[1] == a, " ";
  var n: string; if s[1] != null { n := s[1].Name(); print n, " "; }
  var m: map<int, P?> := map[1 := null, 2 := a]; p := m[1]; print p == null, " ", m[2] == a, " ";
  var i: imap<int, P?> := imap[1 := null]; p := i[1]; print p == null, " ";
  var t: (P?, int, object?) := (null, 1, null); p := t.0; print p == null, " ", t.2 == null, " ";
  var (t0, _, t2) := t; print t0 == null, " ", t2 == null, " ", match t case (p0, _, p2) => p0 == null && p2 == null, "\n";
  var o: seq<object?> := [null, a]; var x: object? := o[0]; print x == null, " ", o[1] == a, " ";
  var u: seq<Sub> := [null, a]; var y: Sub := u[0]; print y == null, " ", u[1] == a, " ";
  var c: seq<A?> := [null, a]; var z: A? := c[0]; print z == null, " ", c[1] == a, " "; // the null of a class is typed
  s := c; print s[0] == null, " ", s[1] == a, "\n";
}

method Arrays() {
  var b := new P?[3](_ => null);
  var s: seq<array?<P?>> := [null, b]; var x: array?<P?> := s[0]; var y: array?<P?> := s[1];
  print x == null, " ", if y == null then 0 else y.Length, " ", b[..][2] == null, " ";
  var m: map<int, array?<P?>> := map[1 := null, 2 := b]; x := m[1]; y := m[2]; print x == null, " ", y == b, " ";
  var t: (array?<P?>, int) := (null, 1); x := t.0; print x == null, " ";
  var (t0, _) := t; print t0 == null, " ";
  var v: seq<(V, array?<P?>)> := [(1, null), (2, b)]; var w: seq<(T, array?<P?>)> := v; // converts each tuple
  print w[0].1 == null, " ", w[1].1 == b, " ";
  var f: array?<P?> -> V := (z: array?<P?>) => if z == null then 4 else 5; var h: array?<P?> -> T := f; // converts the results
  print h(null).N(), h(b).N(), "\n";
}

method Generic(a: A) {
  var s: seq<P?> := [null, a];
  var g := new G<P?>(s[0]); var r := g.First(s); print g.f == null, " ", r == null, " ", Get(s, 0) == null, " ", Get(s, 1) == a, " ", First((s[0], 1)) == null, " ";
  var d := new Defaults(); print d.c.0 == null, " ", d.c.1 == null, "\n";
}

method Quantifiers(a: A) {
  var s: seq<P?> := [null, a]; var t: set<object?> := {null}; var m: map<int, P?> := map[1 := null];
  print forall x | x in s :: x == null, " ", exists x | x in s :: x == null, " ", forall x | x in t :: x == null, " ";
  print forall x | x in m.Values :: x == null, " ", exists x | x in m.Items :: x.1 != null, " ", |set x | x in s :: x|, " ";
  var k :| k in s && k == null; print k == null, "\n";
}

method Main() {
  var a := new A();
  Elements(a); Arrays(); Generic(a); Quantifiers(a);
}
