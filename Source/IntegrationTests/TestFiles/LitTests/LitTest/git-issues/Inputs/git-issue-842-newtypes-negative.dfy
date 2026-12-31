// The equalities of git-issue-842-newtypes.dfy are proved from the values, not from a contradiction

newtype Str = s: string | |s| <= 16
datatype One = One(s: Str)

method Control() {
  var s': Str := ("a" + "b") as Str;
  assert One("ab") == One(s');
  assert One("ab") != One(s');  // error
}

method Other(s: Str, s': Str) {
  assert One(s) == One(s');  // error
}
