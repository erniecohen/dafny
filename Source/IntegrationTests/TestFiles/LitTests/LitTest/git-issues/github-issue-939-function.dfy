// NONUNIFORM: Rust-specific rejection.
// RUN: %exits-with 3 %baredafny run %args --enforce-determinism --target=rs "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiled default would be 0, which is not odd.

type Odd = x: int | x % 2 == 1 witness 7
datatype D<T(0)> = D(x: int) { const c: T }
function F<T(0)>(x: int): T { D<T>.D(x).c }
method Main() {
  print F<Odd>(0) % 2 == 1, "\n";
}
