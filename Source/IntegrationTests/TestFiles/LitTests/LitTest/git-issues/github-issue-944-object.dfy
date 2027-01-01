// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Classes and traits that name object as a parent

module P1 {
  trait Tr extends object { function F(): int }
  class C extends Tr { constructor() {} function F(): int { 5 } }
  method RunAll() { var c := new C(); var t: Tr := c; print c.F(), " ", t.F(), "\n"; }
}

module P2 {
  trait G extends object { method m() { print "m\n"; } }
  trait P extends G { }
  class C extends P { constructor() {} }
  method RunAll() {
    var c := new C(); var o: object := c;
    print o == c, "\n";
    var p: P := c; p.m(); var g: G := p; g.m();
  }
}

module P3 {
  trait T extends object { function F(): int }
  trait U extends object, T { function G(): int { F() + 1 } }
  class C extends object, U { constructor() {} function F(): int { 1 } }
  class D extends object { const n: int constructor(n: int) { this.n := n; } }
  trait Gen<X> extends object { function H(x: X): X }
  class E extends Gen<int>, object { constructor() {} function H(x: int): int { x + 1 } }
  method RunAll() {
    var c := new C(); var u: U := c; var t: T := c; var o: object := c;
    print c.F(), u.G(), t.F(), o == c, o is C, "\n";
    var d := new D(3); print d.n, "\n";
    var e := new E(); var g: Gen<int> := e; print g.H(4), "\n";
    var o2: object := d; print o2 == o, "\n";
  }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
}
