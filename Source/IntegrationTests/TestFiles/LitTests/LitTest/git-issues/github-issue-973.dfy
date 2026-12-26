// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-traits=full --general-newtypes=true

// A value of a newtype that extends a trait is boxed when it becomes a value of the trait. So, a conversion between the newtype and the
// trait also has to be compiled where the types differ only in a type argument, or where the newtype instantiates a type parameter.
// https://github.com/erniecohen/dafny/issues/973

method Main() {
  Reported.Test();
  Values.Test();
  Members.Test();
  Patterns.Test();
}

module Reported {
  trait Tr {
    method Say()
  }

  newtype A extends Tr = x: int | 0 <= x < 100 {
    method Say() { print "A", this as int, "\n"; }
  }

  newtype Q extends Tr = x: int | 0 <= x < 100 {
    method Say() { print "Q", this as int, "\n"; }
  }

  newtype QQ extends Tr = q: Q | q < 50

  method Gen<T extends Tr>(t: T) {
    var r: Tr := t;
    r.Say();
  }

  method Test() {
    var a: A := 7;
    Gen(a);

    var s: seq<A> := [7];
    var t: seq<Tr> := s;
    t[0].Say();

    var f: int -> A := (i: int) => 7;
    var g: int -> Tr := f;
    var v := g(0);
    v.Say();

    var h: nat -> A := (i: nat) => 7;
    var arr := new Tr[2](h);
    arr[1].Say();

    var q: QQ := 7;
    var u: Tr := q;
    u.Say();
  }
}

// Conversions of values that contain values of a newtype
module Values {
  trait Tr { function f(): int }
  newtype A extends Tr = x: int | 0 <= x < 100 { function f(): int { 1000 + this as int } }
  newtype Big extends Tr = int { function f(): int { this as int } }
  newtype Ch extends Tr = c: char | 'a' <= c <= 'z' witness 'a' { function f(): int { this as int } }
  newtype R extends Tr = real { function f(): int { 7 } }
  newtype Bo extends Tr = bool { function f(): int { if this as bool then 1 else 0 } }
  newtype Bv extends Tr = bv8 { function f(): int { this as int } }
  datatype List<+T> = Nil | Cons(head: T, tail: List<T>)
  datatype Opt<+T> = None | Some(v: T)
  datatype Fn<!T> = Fn(g: T -> T)
  datatype Cov<+T> = Cov(g: int -> T, s: seq<T>, p: (T, int))
  datatype Tree<+T> = Node(v: T, kids: seq<Tree<T>>)
  datatype Phantom<+T> = Phantom(x: int)
  function Sum(l: List<Tr>): int {
    match l
    case Nil => 0
    case Cons(h, t) => h.f() + Sum(t)
  }
  function SumTree(t: Tree<Tr>): int { t.v.f() + if |t.kids| == 0 then 0 else SumTree(t.kids[0]) }
  function Take(t: Tr): int { t.f() }
  function Apply(g: Tr -> int, a: A): int { var h: A -> int := g; h(a) }
  method Gen<T(==) extends Tr>(xs: seq<T>, x: T) {
    var t: seq<Tr> := xs;
    print |t|, " ", Take(x), " ";
    if |t| > 0 { print t[0].f(), " "; }
    var l: List<Tr> := Cons(x, Cons(x, Nil));
    var lt: List<T> := Cons(x, Nil);
    var l2: List<Tr> := lt;
    print Sum(l), " ", Sum(l2), " ";
    var o: Opt<Tr> := Some(x);
    var tr: Tr := x;
    print o.v.f(), " ", (tr as T) == x, " ";
    var u: seq<T> := t as seq<T>;
    print |u|, "\n";
  }
  method Displays(a: A, g: Big, t: Tr) {
    var w: Tr := var q := a; q;
    var m: map<int, Tr> := map[1 := t];
    var s: seq<Tr> := [a, g, t][0 := g];
    var c: seq<Tr> := seq(3, i => a);
    print w.f(), " ", m[1].f(), " ", s[0].f(), " ", s[1].f(), " ", c[2].f(), "\n";
  }
  method Outs(a: A) returns (t: Tr, s: seq<Tr>) ensures |s| == 1 { t := a; s := [a]; }
  class Cell {
    var t: Tr
    var s: seq<Tr>
    constructor(a: A) { t := a; s := [a]; }
  }
  method Test() {
    var a: A := 5; var g: Big := 6; var ch: Ch := 'c'; var bv: Bv := 9; var bo: Bo := true; var r: R := 1.5;
    Gen([a, a], a); Gen([g], g); Gen([ch], ch); Gen([bv], bv); Gen([bo], bo); Gen([r], r);
    Displays(a, g, r);
    var ss: seq<seq<A>> := [[a, 6], [7]];
    var tt: seq<seq<Tr>> := ss;
    print tt[0][1].f(), " ", |tt[1]|, "\n";
    var back := tt as seq<seq<A>>;
    print back, " ", back == ss, " ", tt is seq<seq<A>>, "\n";
    var ms: map<int, seq<A>> := map[1 := [a]];
    var mt: map<int, seq<Tr>> := ms;
    print mt[1][0].f(), " ", mt as map<int, seq<A>>, "\n";
    var p: (A, Big, Ch) := (a, g, ch);
    var pt: (Tr, Tr, Tr) := p;
    print pt.0.f(), " ", pt.1.f(), " ", pt.2.f(), " ", pt as (A, Big, Ch), "\n";
    var l: List<Ch> := Cons(ch, Cons('d', Nil));
    var lt: List<Tr> := l;
    print Sum(lt), " ", lt as List<Ch>, "\n";
    var tree: Tree<A> := Node(a, [Node(6, []), Node(7, [])]);
    var trt: Tree<Tr> := tree;
    print SumTree(trt), " ", trt as Tree<A>, "\n";
    var cov: Cov<A> := Cov(i => a, [a], (a, 1));
    var cot: Cov<Tr> := cov;
    print cot.g(0).f(), " ", cot.s[0].f(), " ", cot.p.0.f(), "\n";
    var ph: Phantom<A> := Phantom(3); var pht: Phantom<Tr> := ph; print pht, "\n";
    print Apply(Take, a), " ", Apply((t: Tr) => t.f() + 1, a), "\n";
    var h: (int, int) -> A := (x, y) => a; var ht: (int, int) -> Tr := h; print ht(1, 2).f(), "\n";
    var hh: int -> int -> A := x => y => a; var hht: int -> int -> Tr := hh; print hht(1)(2).f(), "\n";
    var o, os := Outs(a); print o.f(), " ", os[0].f(), "\n";
    var c := new Cell(a); c.t := g; c.s := [a, g]; print c.t.f(), " ", c.s[1].f(), "\n";
    var so: seq<Opt<A>> := [Some(a), None]; var st: seq<Opt<Tr>> := so;
    print st[0].v.f(), " ", st[1].None?, " ", st as seq<Opt<A>>, "\n";
    var str: seq<Ch> := ['x', 'y']; var strt: seq<Tr> := str; print strt[1].f(), " ", strt as seq<Ch>, "\n";
    var arr := new A[2](i => 3); var sa: seq<Tr> := arr[..]; print sa[1].f(), "\n";
    var mx := new Tr[2, 2]((i, j) requires 0 <= i < 2 => (i as A)); print mx[1, 0].f(), "\n";
  }
}

// Type parameters with a bound, members that are inherited or overridden, and tests of the type
module Members {
  trait Tr { function f(): int }
  trait Sub extends Tr { }
  newtype A extends Sub = x: int | 0 <= x < 100 { function f(): int { 1000 + this as int } }
  newtype N1 extends Tr = x: int | 0 <= x < 1000 {
    function f(): int { this as int }
    function g(): int { 1 }
  }
  newtype N2 extends Tr = q: N1 | q < 50
  newtype N3 extends Tr = q: N2 | q < 20
  trait Tm { method M(k: int, t: Tr) returns (r: int, u: Tr) method One(x: int) returns (y: int) method Z() }
  newtype M1 extends Tm = x: int | 0 <= x < 1000 {
    method M(k: int, t: Tr) returns (r: int, u: Tr) { r := k + this as int; u := t; }
    method One(x: int) returns (y: int) { y := x * this as int; }
    method Z() { print "Z", this as int, " "; }
  }
  newtype M2 extends Tm = q: M1 | q < 50
  newtype S1 extends Tr = s: seq<int> | |s| < 9 { function f(): int { |this| } }
  newtype S2 extends Tr = s: S1 | |s| < 5
  newtype C1 extends Tr = c: char | c < 'z' witness 'a' { function f(): int { this as int } }
  newtype C2 extends Tr = c: C1 | c < 'd' witness 'b'
  datatype Rose<+T> = Rose(v: T, kids: map<int, Rose<T>>, more: seq<seq<T>>)
  trait Holder<T> { function Get(): T method Put(t: T) returns (r: T) }
  class HT extends Holder<Tr> {
    constructor() {}
    function Get(): Tr { 4 as A }
    method Put(t: Tr) returns (r: Tr) { r := t; }
  }
  trait TB<T extends Tr> {
    method B(x: T) returns (t: Tr) { t := x; }
    function F(x: T): Tr { x }
    method L(xs: seq<T>) returns (ts: seq<Tr>) ensures |ts| == |xs| { ts := xs; }
  }
  class CB extends TB<A> { constructor() {} }
  newtype NB extends TB<A> = int
  datatype DB<T extends Tr> = DB(x: T) | DC {
    method B() returns (t: Tr) requires DB? { t := x; }
    function F(): Tr requires DB? { x }
    function L(): T -> Tr { (y: T) => var t: Tr := y; t }
    const K := (y: T) => var t: Tr := y; t
    static method S(y: T) returns (t: Tr) { t := y; }
  }
  class Kl<T extends Tr> {
    var x: T
    constructor(x: T) { this.x := x; }
    method B() returns (t: Tr) { t := x; }
    method L() returns (g: T -> Tr) { g := (y: T) => var t: Tr := y; t; }
    method Bs() returns (t: seq<Tr>) ensures |t| == 2 { t := [x, x]; }
  }
  method Rt(t: Tr) {
    if t is A { print "A", t as A, " "; }
    if t is N1 { print "N1:", t as N1, " "; }
    if t is N2 { print "N2:", t as N2, " "; }
    print "\n";
  }
  method UpDown<T extends Tr>(s: seq<Tr>, w: T) returns (r: seq<T>) requires s is seq<T> { r := s as seq<T>; }
  method Idm<T extends Tr>(x: T) returns (r: T) { r := x; }
  method Two<T extends Tr>(x: T) returns (r: T, s: seq<T>, k: int) ensures |s| == 2 { r, s, k := x, [x, x], 3; }
  function Idf<T extends Tr>(x: T): T { x }
  function Ids<T extends Tr>(x: T): seq<T> { [x] }
  method Rec<T extends Tr>(n: nat, x: T) returns (r: T, s: seq<T>) {
    if n == 0 { return x, [x]; }
    r, s := Rec(n - 1, x);
    var t: Tr := Idm(r);
    print t.f(), " ";
  }
  method Out(a: A, n: N1) {
    var b := Idm(a); var g: Tr := Idf<A>(a); var u: Tr := n; var g2: Tr := Idf<Tr>(u);
    var gs: seq<Tr> := Ids<A>(a); var gs2: seq<Tr> := Ids<Tr>(u);
    print b.f(), " ", g.f(), " ", g2.f(), " ", gs[0].f(), " ", gs2[0].f(), "\n";
    var r, s, k := Two<A>(a); print r.f(), " ", s[1].f(), " ", k, " ";
    var r2, s2, k2 := Two<Tr>(u); print r2.f(), " ", s2[1].f(), " ", k2, "\n";
    var x, y := Rec(2, a); print x.f(), " ", |y|, "\n";
  }
  method Test() {
    var a: A := 9; Out(a, 6);
    var n2: N2 := 7; var n3: N3 := 8; var t: Tr := n2; print t.f(), " "; t := n3; print t.f(), " ", "\n";
    var m2: M2 := 3; var tm: Tm := m2; var r, u := tm.M(1, t); var y := tm.One(5);
    print r, " ", u.f(), " ", y, " "; tm.Z(); print "\n";
    var s2: S2 := [1, 2]; t := s2; print t.f(), " "; var c2: C2 := 'b'; t := c2; print t.f(), "\n";
    Rt(5 as A); Rt(n2); Rt(5 as N1);
    var ro: Rose<A> := Rose(1, map[1 := Rose(2, map[], [[3]])], [[4, 5]]); var rt: Rose<Tr> := ro;
    print rt.kids[1].more[0][0].f(), " ", rt.more[0][1].f(), " ", rt.kids[1].v.f(), "\n";
    var ht: Holder<Tr> := new HT(); t := ht.Put(a); print t.f(), " ", ht.Get().f(), "\n";
    var cb := new CB(); t := cb.B(a); print t.f(), " ", cb.F(a).f(), " "; var tb: TB<A> := cb;
    t := tb.B(a); var ts := tb.L([a]); print t.f(), " ", tb.F(a).f(), " ", ts[0].f(), " ";
    var nb: NB := 1; t := nb.B(a); print t.f(), " ", nb.F(a).f(), "\n";
    var db := DB(a); t := db.B(); print t.f(), " ", db.F().f(), " "; t := DB.S(a); print t.f(), "\n";
    var k := new Kl(a); t := k.B(); var ks := k.Bs(); print t.f(), " ", ks[1].f(), " ";
    var kl := k.L(); print kl(a).f(), " ", db.L()(a).f(), " ", db.K(a).f(), "\n";
    var sub: Sub := a; t := sub; print t.f(), " "; var ss: seq<Sub> := [a]; var st: seq<Tr> := ss;
    print st[0].f(), " ", st as seq<A>, "\n";
    var ud := UpDown<A>([a, a], a); print ud, " "; print "\n";
    var lt: seq<Tr> := [a, n2, s2]; for i := 0 to |lt| { print lt[i].f(), " "; } print "\n";
    var e: set<A> := {a, 9, 10}; print |e|, " ", multiset([a, 9])[a], "\n";
    var tup: ((A, N1), seq<(A, int)>) := ((a, 5), [(a, 1)]);
    var tt: ((Tr, Tr), seq<(Tr, int)>) := tup;
    print tt.0.1.f(), " ", tt.1[0].0.f(), " ", tt as ((A, N1), seq<(A, int)>), "\n";
  }
}

// Patterns whose variables are declared with a trait as their type
module Patterns {
  trait Tr { function f(): int }
  newtype A extends Tr = x: int | 0 <= x < 100 { function f(): int { 1000 + this as int } }
  datatype Pair<+X, +Y> = Pair(a: X, b: Y)
  codatatype Co<+X> = Co(h: X, t: int)
  class Default<T(0)> { var x: T var s: (T, int) constructor() {} }
  function Sequence<T extends Tr>(p: Pair<T, seq<T>>): int requires |p.b| > 0 {
    var Pair(u: Tr, v: seq<Tr>) := p; var w: seq<Tr> := p.b; u.f() + v[0].f() + w[0].f()
  }
  function Tuple(p: (A, seq<A>)): int requires |p.1| > 0 { var (u: Tr, v: seq<Tr>) := p; u.f() + v[0].f() }
  function Nested<T extends Tr>(p: Pair<Pair<A, T>, (T, int)>): int {
    var Pair(Pair(u: Tr, w: Tr), (v: Tr, k)) := p; u.f() + v.f() + w.f() + k
  }
  function Codata(p: Co<A>): int { var Co(u: Tr, k) := p; u.f() + k }
  function Down(p: Pair<Tr, seq<Tr>>): int requires p is Pair<A, seq<A>> && |p.b| > 0 {
    var Pair(u: A, v: seq<A>) := p as Pair<A, seq<A>>; u.f() + v[0].f()
  }
  function Inside<T extends Tr>(p: Pair<A, seq<T>>, a: A): int requires |p.b| > 0 {
    1 + (var Pair(u: Tr, v: seq<Tr>) := p; u.f() + v[0].f()) + (var t: Tr := a; t.f()) + (var (x: Tr, k) := (a, 2); x.f() + k)
  }
  method Statement<T extends Tr>(p: Pair<Pair<A, T>, (T, seq<T>)>) requires |p.b.1| > 0 {
    var Pair(Pair(u: Tr, w: Tr), (v: Tr, k: seq<Tr>)) := p;
    print u.f() + v.f() + w.f() + k[0].f(), " ";
    var g := (r: Pair<T, int>) => var Pair(t: Tr, z) := r; t.f() + z;
    print g(Pair(p.a.b, 3)), "\n";
  }
  method Test() {
    var a: A := 7;
    Statement(Pair(Pair(a, a), (a, [a])));
    print Sequence(Pair(a, [a])), " ", Tuple((a, [a])), " ", Nested(Pair(Pair(a, a), (a, 2))), " ";
    print Codata(Co(a, 1)), " ", Down(Pair(a, [a])), " ", Inside(Pair(a, [a]), a), "\n";
    var d := new Default<A>(); var e := new Default<bool>();
    print d.x, " ", d.s, " ", e.x, "\n";
  }
}
