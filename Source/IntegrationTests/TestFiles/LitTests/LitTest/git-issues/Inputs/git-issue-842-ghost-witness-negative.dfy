// A type with a ghost witness has no default value that a program can read

newtype Pos = x: int | 0 < x ghost witness 1

method Local() returns (r: Pos) {
}  // error: r is not assigned

method Array() {
  var a := new Pos[1];  // error: the elements are not initialized
}

method Control(p: Pos) {
  assert p as int > 0;
  assert p as int == 1;  // error: the ghost witness is only one of the values
}
