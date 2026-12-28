// RUN: %exits-with 2 %resolve --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The compiled conversion from a newtype to a trait that it extends changes the representation of the elements of a collection. For
// sets, multisets and the keys of maps, it would have to keep equality and cardinality. The resolver rejects these conversions.
// https://github.com/erniecohen/dafny/issues/973

trait Tr {
  function f(): int
}

newtype A extends Tr = x: int | 0 <= x < 100 {
  function f(): int { this as int }
}

// The elements of sets and multisets and the keys of maps are compared with each other

method Sets(s: set<A>, i: iset<A>, m: multiset<A>, k: map<A, int>) {
  var s': set<Tr> := s;
  var i': iset<Tr> := i;
  var m': multiset<Tr> := m;
  var k': map<Tr, int> := k;
}

datatype WithSet<+T> = WithSet(s: set<T>)

method Field(w: WithSet<A>) {
  var w': WithSet<Tr> := w;
}
