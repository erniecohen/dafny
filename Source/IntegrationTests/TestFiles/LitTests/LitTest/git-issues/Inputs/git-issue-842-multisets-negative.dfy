// The facts of git-issue-842-multisets.dfy are proved from the values, not from a contradiction

method Control() {
  var m := multiset{1, 2, 2}[2 := 0];
  assert m == multiset{1};
  assert m != multiset{1};  // error
}

method Other(m: multiset<int>) {
  assert m[2 := 0] == m;  // error: 2 may be in m
}
