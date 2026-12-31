// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Static members of a trait, and members of a parent trait called on this

module P1 {
  trait Tr { function F(): int static method S() { print "S\n"; } }
  class C extends Tr { constructor() {} function F(): int { 5 } }
  method RunAll() { var t := new C(); var u: Tr := t; print u.F(), "\n"; Tr.S(); }
}

module P2 {
  trait Tr { function F(): int static method S() { print "S\n"; } static function G(x: int): int { x + 1 } static const K := 5
    static method P<X>(x: X) returns (r: X) { r := x; } method I() { S(); print G(3), K, "\n"; } }
  trait Sub extends Tr { static function Own(): int { G(1) } }
  class C extends Sub { constructor() {} function F(): int { 5 + K } }
  trait Ge<X(0)> { static function Id(x: X): X { x } static function N(): int { 3 } }
  class CG extends Ge<int> { constructor() {} }
  method RunAll() {
    var t := new C(); var u: Tr := t; print u.F(), "\n"; Tr.S(); C.S(); u.S(); u.I();
    print Tr.G(1), C.G(2), Tr.K, C.K, Sub.Own(), Sub.G(3), "\n";
    var p := Tr.P(true); print p, "\n";
    print Ge<bool>.Id(true), CG.Id(4), Ge<int>.N(), "\n";
    var f := Tr.G; print f(8), "\n";
  }
}

module P3 {
  trait T { var x: int const k: int function F(): int method M(y: int) modifies this { x := y; } static function St(): int { 9 } }
  trait U extends T { function G(): int { F() + k + St() } method N() modifies this { M(F() + 1); print x, "\n"; } }
  trait V<X> { method Put(x: X) { print x, "\n"; } function Id(x: X): X { x } }
  trait V2<Y> extends V<Y> { method Both(y: Y) { Put(y); var z := Id(y); print z, "\n"; } }
  trait V3 extends V2<int> { method All() { Both(3); Put(4); } }
  class C extends U, V3 { constructor() { k := 2; x := 0; } function F(): int { 1 } method Q() { All(); print Id(7), "\n"; } }
  method RunAll() { var c := new C(); print c.G(), "\n"; c.N(); c.Q(); c.Both(8); }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
}
