type Constrained<X> = x: X | true
type Second<A, B> = seq<B>
type Nested<X> = seq<Second<int, X>>

method M<Y>() {
  var a: set<Constrained<Y>>;
  var b: set<Second<int, Y>>;
  var c: set<Nested<Y>>;
  var d: set<Second<Y, int>>;
}
