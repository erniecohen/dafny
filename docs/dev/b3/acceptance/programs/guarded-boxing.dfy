// A generic function boxes its argument and unboxes its result ($Box, $Unbox, $Is).
function Id<T>(x: T): T { x }

datatype Pair = Pair(a: int, b: bool)

method BoxTrue() {
  assert Id(3) == 3;
  assert Id(true);
  assert Id(Pair(1, false)).a == 1;
}

method BoxFalse() {
  assert Id(3) == 4;
}

method BoxDatatypeFalse() {
  assert Id(Pair(1, false)).b;
}
