// The default value is checked, whatever the witness of the base type

type S = x: int | x >= 0 witness 5
type Bad = s: S | s != 0  // error: 0 is not a value of Bad, although the witness 5 of S is

type T = s: S | s != 5

method Control() {
  var a := new T[1];
  assert a[0] == 0;  // error: nothing says which T is the default
}
