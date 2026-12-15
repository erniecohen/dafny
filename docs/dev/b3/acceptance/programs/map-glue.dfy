// Finite maps over the prelude's Map glue: update, select, domain and cardinality.
method MapTrue() {
  var m := map[1 := 2, 3 := 4];
  assert m[1] == 2;
  assert 3 in m;
  var m2 := m[1 := 5];
  assert m2[1] == 5 && m2[3] == 4;
  assert 7 !in m2;
}

method MapFalse() {
  var m := map[1 := 2];
  var m2 := m[1 := 5];
  assert m2[1] == 2;
}

method IMapFalse() {
  var m := imap i: int | 0 <= i :: i + 1;
  assert m[2] == 2;
}
