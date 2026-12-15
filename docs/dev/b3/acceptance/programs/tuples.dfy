// Tuples are a built-in datatype with boxed components.
method TupleTrue() {
  var t := (1, true);
  assert t.0 == 1 && t.1;
  var (a, b) := t;
  assert a == 1 && b;
}

method TupleFalse() {
  var t := (1, true);
  assert t.0 == 2;
}

function Swap<A, B>(p: (A, B)): (B, A) { (p.1, p.0) }

method SwapFalse() {
  assert Swap((1, 2)) == (1, 2);
}
