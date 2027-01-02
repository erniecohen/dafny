// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// Only some types have finitely many allocated values.

datatype Pair = Pair(c: object, d: set<object?>, b: bool)
datatype List = Nil | Cons(c: object?, tail: List)
datatype Wrap<T> = Wrap(t: T)

datatype Phantom<T> = Phantom(c: object)
datatype Nested<T> = One(t: T) | Two(n: Nested<(T, T)>)

method Finite() {
  ghost var references := set o: object | allocated(o);
  ghost var pairs := set p: Pair | allocated(p);
  ghost var wraps := set p: Wrap<Wrap<object>> | allocated(p);
  ghost var tuples := set p: ((object, bool), object) | allocated(p);
  ghost var phantom := set p: Phantom<int> | allocated(p);
  ghost var sets := set p: set<object> | allocated(p);
  ghost var infinite := iset p: seq<object> | allocated(p);
}

method Infinite<T>() {
  ghost var sequences := set p: seq<object> | allocated(p); // error
  ghost var sets := set p: set<seq<object>> | allocated(p); // error
  ghost var lists := set p: List | allocated(p); // error
  ghost var wraps := set p: Wrap<seq<object>> | allocated(p); // error
  ghost var tuples := set p: ((object, int), object) | allocated(p); // error
  ghost var nested := set p: Nested<object> | allocated(p); // error
  ghost var parameters := set p: T | allocated(p); // error
}
