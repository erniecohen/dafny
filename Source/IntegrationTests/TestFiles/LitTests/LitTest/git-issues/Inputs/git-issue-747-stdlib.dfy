method M(x: int) returns (y: int) { y := x; }

method LibraryNegative(x: int) {
  var y := x;
  assert y == x + 1;
}

method LibraryVacuity(x: int) {
  var y := x;
  assert y == x;
  assert false;
}
