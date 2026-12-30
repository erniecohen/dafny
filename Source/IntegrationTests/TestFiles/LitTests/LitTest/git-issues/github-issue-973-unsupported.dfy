// NONUNIFORM: Which conversions are rejected depends on the compiler
// RUN: %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %exits-with 3 %run --no-verify --target cs --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %exits-with 3 %run --no-verify --target java --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %exits-with 3 %run --no-verify --target js --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %exits-with 3 %run --no-verify --target go --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %exits-with 3 %run --no-verify --target py --type-system-refresh --general-traits=full --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Conversions between a newtype and a trait that it extends that are rejected, because they are not compiled. Before, some of
// these gave a program that does not build, or that computes with values that are not boxed.
// https://github.com/erniecohen/dafny/issues/973

trait Tr {
  function f(): int
}

newtype A extends Tr = x: int | 0 <= x < 100 {
  function f(): int { this as int }
}

codatatype Stream<+T> = More(head: T, tail: Stream<T>)

method Lazy(s: Stream<A>) {
  var s': Stream<Tr> := s;
}

datatype Consumer<-T> = Consumer(g: T -> int, n: int)

// Only C# rejects this one

method Contravariant(c: Consumer<Tr>) returns (d: Consumer<A>) {
  d := c;
}

// Its type argument grows without bound, so there is no finite converter
datatype Nested<+T> = Leaf | Nested(value: T, next: Nested<(T, T)>)

method Grow(n: Nested<A>) {
  var n': Nested<Tr> := n;
}

// Iterators have no type descriptors for their type parameters, except in C#

iterator Iter<T extends Tr>(x: T) yields (y: seq<Tr>)
{
  yield [x];
}
