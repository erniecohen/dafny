// RUN: %run --target cs --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Type tests of traits that extend a trait indirectly

module P1 {
  trait A {}
  trait B extends A {}
  trait C extends B {}
  datatype D extends C = D(n: int)
  method RunAll() { var a: A := D(1); print a is C, "\n"; }
}

module P2 {
  trait A { function Name(): string }
  trait B extends A {}
  trait B2 extends A {}
  trait C extends B, B2 {}
  trait E extends C {}
  datatype D extends C = D(n: int) { function Name(): string { "D" } }
  datatype DE extends E = DE(n: int) { function Name(): string { "DE" } }
  datatype OnlyB extends B = OnlyB { function Name(): string { "OnlyB" } }
  datatype OnlyA extends A = OnlyA { function Name(): string { "OnlyA" } }
  trait GA<T> {}
  trait GB<U> extends GA<U> {}
  trait GC<V> extends GB<V> {}
  datatype G extends GC<int> = G
  datatype G2 extends GB<int> = G2
  method Test(a: A) {
    print a.Name(), " ", a is B, a is B2, a is C, a is E, a is D, "\n";
    if a is C { var c := a as C; var b: B := c; print c.Name(), b is E, b is C, "\n"; }
  }
  method RunAll() {
    Test(D(1)); Test(DE(2)); Test(OnlyB); Test(OnlyA);
    var g: GA<int> := G; print g is GC<int>, g is GB<int>; g := G2; print g is GC<int>, g is GB<int>, "\n";
  }
}

module P3 {
  trait A { function N(): int }
  trait O extends object, A {}
  trait P extends A {}
  datatype D extends P = D { function N(): int { 2 } }
  method RunAll() { var a: A := D; print a.N(), a is P, "\n"; }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
  P3.RunAll();
}
