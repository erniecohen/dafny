// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"

// Regression (https://github.com/erniecohen/dafny/issues/1019): the C# code did not compile for a datatype with a field whose type is a
// tuple with a ghost component, and for the conversion of an ORDINAL to a newtype with a native type.

trait T {
  function V(): int
}

class K extends T {
  constructor() {}
  function V(): int { 5 }
}

datatype One<+A> = One(p: (A, ghost int), q: int)
datatype Two<+A> = Two(p: (A, ghost int, A), s: seq<(ghost bool, A)>)
datatype Nested<+A> = Nested(p: (ghost int, seq<A>))

method Tuples() {
  var k := new K();
  var one: One<K> := One((k, ghost 3), 4);
  var one': One<T> := one;
  print one'.p.0.V(), " ", one'.q, "\n";
  var two: Two<K> := Two((k, ghost 3, k), [(ghost true, k)]);
  var two': Two<T> := two;
  print two'.p.2.V(), " ", |two'.s|, " ", two'.s[0].1.V(), "\n";
  var nested: Nested<K> := Nested((ghost 1, [k]));
  var nested': Nested<T> := nested;
  print nested'.p.1[0].V(), "\n";
  var tuple: (K, ghost int, int) := (k, ghost 1, 2);
  var tuple': (T, ghost int, int) := tuple;
  print tuple'.0.V(), " ", tuple'.2, "\n";
}

newtype u8 = x: int | 0 <= x < 256

method Main() {
  Tuples();
  var o: ORDINAL := 200;
  var b: u8 := o as u8;
  print b, "\n";
}
