// NONUNIFORM: Rust-specific rejection.
// RUN: %exits-with 3 %baredafny run %args --enforce-determinism --target=rs --type-system-refresh --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiled default would be 0, which is not odd. Only the type D<Odd> tells: the call goes through the trait.

type Odd = x: int | x % 2 == 1 witness 7
trait Tr<T> {
  method Check()
}
datatype D<T(0)> extends Tr<T> = D(x: int) {
  const c: T
  method Check() {
    print c, "\n";
  }
}
method Main() {
  var o: D<Odd> := D(1);
  var d: Tr<Odd> := o;
  d.Check();
}
