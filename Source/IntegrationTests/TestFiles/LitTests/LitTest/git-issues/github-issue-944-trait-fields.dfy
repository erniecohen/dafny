// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Fields of a trait, which the constructors of its classes assign

module P1 {
  trait Tr { const t: int }
  class TC extends Tr { constructor() ensures t == 6 { t := 6; } }
  method RunAll() { var c := new TC(); print c.t, "\n"; }
}

module P2 {
  trait T { const t: int var v: int method Inc() modifies this { v := v + t; } function Get(): int reads this { v } }
  trait U extends T { const u: string }
  trait G<X> { const x: X var y: X method Swap(z: X) modifies this ensures y == z { y := z; } }
  class C extends U { var own: int constructor(a: int) { t := a; v := 1; u := "u"; own := a; } }
  class D extends T, G<bool> {
    constructor(a: int) ensures t == a { t, v := a, 2; x := true; y := x; new; v := v + 1; Swap(false); }
  }
  class E<X> extends G<X> { const w := 5 constructor(p: X, q: X) { x := p; y := q; } }
  class F extends G<seq<int>> { constructor() { x := [1, 2]; y := x + [3]; } }
  trait K { const k := 9 const l: int }
  class M extends K { constructor() { l := 8; } }
  method RunAll() {
    var c := new C(3); c.Inc(); print c.t, c.v, c.u, c.own, c.Get(), "\n";
    var t: T := c; t.v := 10; t.Inc(); print t.v, c.v, t.t, "\n";
    var d := new D(4); print d.t, d.v, d.x, d.y, "\n";
    var g: G<bool> := d; g.y := true; print g.x, g.y, d.y, "\n";
    var e := new E("a", "b"); print e.x, e.y, e.w, "\n"; e.y := e.x; print e.y, "\n";
    var f := new F(); print f.x, f.y, "\n";
    var m := new M(); print m.k, m.l, "\n";
    var c1: T := c; var d1: T := d; var ts: seq<T> := [c1, d1]; print ts[0].v + ts[1].v, "\n";
  }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
}
