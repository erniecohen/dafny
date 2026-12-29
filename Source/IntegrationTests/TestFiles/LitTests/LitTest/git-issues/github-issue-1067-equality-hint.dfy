// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false "%S/Inputs/github-issue-1067-equality-hint-legacy.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The hint of an error about equality looks at the type that a type synonym or subset type stands for. The number and
// the order of the type parameters can differ between the two, which was a crash.

module Hidden {
  export
    provides Id, Opaque
  type Id<X> = X
  type Opaque
}

newtype Pairs<A, B> = seq<(A, B)>
type Same<X> = Pairs<X, X>
type SameAgain<X> = Same<X>
newtype Short<T> = seq<T>
type FunctionShort = Short<int -> int>
newtype Entries<K, V> = map<K, V>
type IntEntries<V> = Entries<int, V>
type Constrained<X> = x: X | true
type Renamed = Hidden.Opaque
datatype Box<T> = Box(t: T)
type Flipped<A, B> = Box<(B, A)>
type OnlySecond<A, B> = Box<B>

method FewerArguments<Y>() {
  var a: set<Same<int -> int>>;
  var b: set<SameAgain<int -> int>>;
  var c: set<FunctionShort>;
  var d: set<IntEntries<int -> int>>;
  var e: set<Same<Y>>;
  var f: set<IntEntries<Y>>;
}

method Hints<Y, Z(==)>() {
  var a: set<Constrained<Y>>;
  var b: set<Hidden.Id<Y>>; // no hint, because the right-hand side of Id is not visible
  var c: set<Renamed>;
  var d: set<Flipped<Y, Z>>;
  var e: set<Flipped<Z, Y>>;
  var f: set<OnlySecond<Z, Y>>;
}

method Supported<Y, Z(==)>() {
  var a: set<Same<Z>>;
  var b: set<IntEntries<Z>>;
  var c: set<Constrained<Z>>;
  var d: set<Flipped<Z, Z>>;
  var e: set<OnlySecond<Y, Z>>;
}
