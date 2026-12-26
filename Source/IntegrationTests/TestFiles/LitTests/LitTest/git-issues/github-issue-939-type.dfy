// NONUNIFORM: Rust-specific rejection.
// RUN: %exits-with 3 %baredafny run %args --enforce-determinism --target=rs "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiled default would be 0, which is not odd.

type Odd = x: int | x % 2 == 1 witness 7
datatype D<T(0)> = D(x: int) { const c: T }
method Main() {
  var d: D<Odd> := D(1);
  assert d.c % 2 == 1;
  print d.c, "\n";
}
