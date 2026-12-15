// Generic sources: type parameters of methods, lemmas and datatypes.
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Length<T>(l: List<T>): nat {
  match l
  case Nil => 0
  case Cons(_, t) => 1 + Length(t)
}

lemma AppendTrue<T>(s: seq<T>, x: T)
  ensures |s + [x]| == |s| + 1
  ensures (s + [x])[|s|] == x
{}

lemma AppendFalse<T>(s: seq<T>, x: T)
  ensures |s + [x]| == |s|
{}

method LengthTrue<T>(x: T) {
  assert Length(Cons(x, Nil)) == 1;
}

method LengthFalse<T>(x: T) {
  assert Length(Cons(x, Cons(x, Nil))) == 1;
}
