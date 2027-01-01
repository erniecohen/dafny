// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1034: a sequence of a class or a datatype may be converted to a sequence of
// a trait. On Java and C#, its array still has the element type of the class or datatype. "s[i := x]", and on Java "+",
// stored elements of other types in a copy of that array, which threw an exception.

trait P extends object { method Name() returns (s: string) }
class A extends P { constructor() { } method Name() returns (s: string) { return "A"; } }
class B extends P { constructor() { } method Name() returns (s: string) { return "B"; } }
trait V { function Show(): string }
datatype V1 extends V = V1(n: int) { function Show(): string { "V1" } }
datatype V2 extends V = V2a | V2b(s: string) { function Show(): string { "V2" } }
method Print(s: seq<P>) { var i := 0; while i < |s| { var n := s[i].Name(); print n; i := i + 1; } print "\n"; }
method PrintV(s: seq<V>) { var i := 0; while i < |s| { print s[i].Show(), " "; i := i + 1; } print "\n"; }
method Append<X>(s: seq<X>, t: seq<X>) returns (r: seq<X>) { r := s + t; }
method Update<X>(s: seq<X>, i: nat, x: X) returns (r: seq<X>) requires i < |s| ensures |r| == |s| { r := s[i := x]; }
method Pair<X>(x: X, y: X) returns (r: seq<X>) ensures |r| == 2 { r := [x, y]; }
method Main() {
  var a := new A(); var b := new B();
  var s: seq<A> := [a, a]; var t: seq<P> := s;
  Print(t + [b]); Print([b] + t); Print(t[0 := b]); Print(t[1 := b][0 := b]);
  var u := t + [b] + t + [b]; Print(u); Print(u[1..]); Print(u[1..][0 := b]); Print((t + t)[1..4] + [b]);
  Print(t[..1] + [b]); Print(t[1..][0 := b]);
  var r := Append(t, [b]); Print(r); r := Append<P>(s, [b]); Print(r); r := Update<P>(s, 0, b); Print(r); Print(r[1..]); Print(r[..1] + r);
  var pa := Pair(a, a); var pp: seq<P> := pa; var q := pp[0 := b]; Print(q); Print(q[..1]); Print(q + pp); Print(pp + q);
  var arr := new P[2](_ => a); arr[0] := b; Print(arr[..]); Print(t + arr[..]);
  var brr := new P[|t|](i requires 0 <= i < |t| => t[i]); brr[0] := b; Print(brr[..]);
  var crr := new A[2](i => a); var c: seq<P> := crr[..]; Print(c + [b]); Print(c[0 := b]); Print(crr[..]);
  var drr: array<P> := new P[] [a, b]; Print(drr[..1] + [b]);
  var sn: seq<A?> := [null, a]; var tn: seq<P?> := sn; print |tn + [b]|, " ", |tn[1 := b]|, " ", |t + [b]|, " ", |tn[1 := null]|, "\n";
  print |multiset(t + [b])|, " ", |set x | x in t + [b]|, " ", (t + [b])[2] == b, " ", b in t + [b], " ", t + [b] == [a, a, b], " ", t + [b] == u[..3], "\n";
  var ss: seq<seq<A>> := [s]; var tt: seq<seq<P>> := ss; Print((tt + [[b]])[1]); Print(tt[0 := [b]][0]); Print(tt[0] + [b]);
  var mm: map<int, seq<A>> := map[1 := s]; var nn: map<int, seq<P>> := mm; Print(nn[1] + [b]);
  var v1: seq<V1> := [V1(1), V1(2)]; var v: seq<V> := v1; PrintV(v + [V2a]); PrintV(v[0 := V2b("x")]); PrintV([V2a as V] + v);
  var ints: seq<int> := [1, 2] + [3]; print ints[0 := 5], ints[1..] + ints, "\n";
  var st: string := "ab" + "cd"; print st[0 := 'x'], " ", (st[1..] + ['y'])[2 := 'z'], "\n";
}
