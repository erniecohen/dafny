// NONUNIFORM: Tests the types that the Rust backend writes for the closures of comprehensions and other expressions
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A comprehension is compiled to a closure that is called at once. Rust has to know the type of its result where a member of
// the result is used. The closure was cast to a type that left this open, and rustc rejected the program. Since rustc reports
// only the first such error of a function, each method tests one kind of use.

datatype Pair = Pair(a: int, s: seq<int>)

trait {:termination false} {:axiom} Shape {
  function Size(): int
}

class Square extends Shape {
  constructor () { }
  function Size(): int { 4 }
}

method Main() {
  var q := [5, 6, 5];
  SetCardinality(q);
  SetMember(q);
  SetOperators(q);
  SetToMultiset(q);
  MapCardinality(q);
  MapSelect(q);
  MapKeys(q);
  MapValues(q);
  MapItems(q);
  MapOperators(q);
  Sequences(q);
  Generic(q);
  Generic([true, true, false]);
  var square := new Square();
  Objects([square, square]);
  LetSuchThat();
  Let(q);
  Lambda(3);
}

method SetCardinality(q: seq<int>) {
  print |set x | x in q|, " ", |set x | x in q && x % 2 == 0 :: [x]|, "\n";
}

method SetMember(q: seq<int>) {
  print 6 in (set x | x in q), " ", 7 in (set x | x in q), "\n";
}

method SetOperators(q: seq<int>) {
  print |(set x | x in q) + {7}|, " ", (set x | x in q) == {5, 6}, " ", (set x | x in q) !! {4}, " ", (set x | x in q) <= {5}, "\n";
}

method SetToMultiset(q: seq<int>) {
  print |multiset(set x | x in q)|, "\n";
}

method MapCardinality(q: seq<int>) {
  print |map x | x in q :: x * x|, "\n";
}

method MapSelect(q: seq<int>)
  requires 6 in q
{
  print (map x | x in q :: x * x)[6], "\n";
}

method MapKeys(q: seq<int>) {
  print |(map x | x in q :: x * x).Keys|, "\n";
}

method MapValues(q: seq<int>) {
  print |(map x | x in q :: x / 7).Values|, "\n";
}

method MapItems(q: seq<int>) {
  print |(map x | x in q :: x / 7).Items|, "\n";
}

method MapOperators(q: seq<int>) {
  print |(map x | x in q :: x)[9 := 9]|, " ", |(map x | x in q :: x) - {5}|, "\n";
}

method Sequences(q: seq<int>)
  requires |q| == 3
{
  print |seq(|q|, i => i * i)|, " ", seq(|q|, i => i * i)[2], " ", |seq(|q|, i => i) + [3]|, "\n";
}

method Generic<T(==)>(q: seq<T>)
  requires |q| == 3
{
  print |set x | x in q|, " ", q[0] in (set x | x in q), " ", |(map x | x in q :: x).Values|, "\n";
}

method Objects(q: seq<Shape>) {
  print |set o | o in q|, " ", |(map o | o in q :: o.Size()).Values|, "\n";
}

method LetSuchThat() {
  print |var s: seq<int> :| s == [1, 2]; s|, " ", (var p: Pair :| p == Pair(3, [1]); p).a, "\n";
}

method Let(q: seq<int>) {
  print (var y := |q|; Pair(y, [y])).a, "\n";
}

method Lambda(n: int) {
  print |((x: int) => [x, x])(n)|, " ", ((x: int) => Pair(x, []))(n).a, "\n";
}
