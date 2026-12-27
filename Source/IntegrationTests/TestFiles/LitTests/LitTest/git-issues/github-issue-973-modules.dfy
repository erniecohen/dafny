// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-traits=full --general-newtypes=true

// Conversions between newtypes and traits that are declared in another module, and those of the operands of a concatenation or a map
// merge. See github-issue-973.dfy and https://github.com/erniecohen/dafny/issues/973.

module Lib {
  trait T { function V(): int  method Show() { print V(), ";"; } }
  trait G<X> { function Get(): X  function Seq(): seq<X> { [Get(), Get()] } }
  newtype U8 extends T = x: int | 0 <= x < 256 { function V(): int { this as int + 1000 } }
  newtype B extends T = x: bv8 | true { function V(): int { this as int + 2000 } }
  newtype I extends T = x: int | true { function V(): int { this as int + 6000 } }
  newtype Big extends T, G<I> = x: int | true witness 3 { function V(): int { this as int + 3000 } function Get(): I { 77 } }
  newtype Sq extends T = x: seq<int> | true { function V(): int { |this| + 4000 } }
  newtype Bo extends T = x: bool | true { function V(): int { if this then 1 else 0 } }
  newtype Ch extends T = x: char | true { function V(): int { this as int } }
}
module App {
  import opened Lib
  datatype O<+A> = No | So(a: A, ghost g: int)
  datatype P<+A, +B> = P(a: A, b: B) { function Swap(): P<B, A> { P(b, a) } }
  trait Maker<A> { method Make(x: A) returns (o: O<A>) ensures o.So?  function Con(s: seq<A>): seq<A> { s } }
  class MT extends Maker<T> { constructor () {}
    method Make(x: T) returns (o: O<T>) ensures o.So? { o := So(x, 0); } }
  class MU extends Maker<I> { constructor () {}
    method Make(x: I) returns (o: O<I>) ensures o.So? { o := So(x, 0); } }
  class H<A extends T> extends Maker<A> { constructor () {}
    method Make(x: A) returns (o: O<A>) ensures o.So? { var t: O<T> := So(x, 0); t.a.Show(); o := So(x, 0); }
    method Deep(n: nat, x: A, acc: seq<T>) returns (r: seq<T>) ensures |r| == |acc| + n { if n == 0 { return acc; } r := Deep(n - 1, x, acc + [x]); }
    static method St(x: A) { var y: T := x; y.Show(); } }
  method Poly<A extends T>(n: nat, x: A, z: O<A>) decreases n { var o: O<T> := z; if o.So? { o.a.Show(); } if n > 0 { Poly<A>(n - 1, x, So(x, 1)); var q: P<A, U8> := P(x, 9); var q2: P<T, T> := q; q2.b.Show(); var q3: P<T, T> := q.Swap(); q3.a.Show(); } }
  method Two<A extends T, C extends T>(a: A, c: C) { Poly(1, a, No); Poly(1, c, So(c, 0)); H<A>.St(a); H.St(c); }
  function Pick<A extends T>(b: bool, x: A, y: T): T { if b then x as T else y }
  function Lam<A extends T>(x: A): int -> T { i => x }
  function Fold<A>(f: (A, int) -> int, s: seq<A>): int { if s == [] then 0 else f(s[0], Fold(f, s[1..])) }
  function Sum<A extends T>(s: seq<A>): int { Fold((x: T, n: int) => x.V() + n, s) }
  method All(s: seq<T>) { for i := 0 to |s| { s[i].Show(); } print "\n"; }
  method Main() {
    var u: U8 := 5; var b: B := 6; var big: Big := 100000000000000000000; var q: Sq := [1, 2]; var bo: Bo := true; var ch: Ch := 'a';
    All([u, b, big, q, bo, ch]);
    var us: seq<U8> := [1, 200, 255]; All(us); var bs: seq<B> := [1, 200, 255]; All(bs); var chs: seq<Ch> := ['a', 'b']; All(chs);
    var qs: seq<Sq> := [[1], []]; All(qs); var bos: seq<Bo> := [true, false]; All(bos); All(us[1..] + us[..1]);
    var g: G<I> := big; All(g.Seq()); var gt: T := g.Get(); gt.Show(); print "\n";
    var mt := new MT(); var o := mt.Make(u); o.a.Show(); var mu := new MU(); var o2: O<T> := mu.Make(5); o2.a.Show();
    var con := mt.Con(us); con[1].Show(); var h := new H<B>(); var o3: O<T> := h.Make(b); o3.a.Show(); var d := h.Deep(3, 9, us); print "\n"; All(d);
    Two(u, b); print "\n"; Two(big, q); print "\n"; Two<T, Ch>(u, ch); print "\n";
    Pick(true, u, b).Show(); Pick(false, u, b).Show(); Lam(q)(0).Show(); print Sum(us), " ", Sum(bs), " ", Sum(qs), "\n";
    var t: T := u; if t is U8 { var v := t as U8; print v, "\n"; }
    var ok: O<T> := So(u, 0); match ok { case So(z, _) => z.Show(); case No => }
    var lr: (T, T) := (u, b); var (l, r) := lr; l.Show(); r.Show(); var pp: P<T, T> := P(u, b); var P(m, k) := pp; m.Show(); k.Show(); print "\n";
    var ts: seq<T> := us + bs[..1]; All(ts); All(us + qs); All([b] + us + [q]);
    var m0: map<int, U8>, m1: map<int, B> := map[1 := 5, 2 := 6], map[2 := 7]; var ms: map<int, T> := m0 + m1; ms[1].Show(); ms[2].Show(); print "\n";
  }
}
