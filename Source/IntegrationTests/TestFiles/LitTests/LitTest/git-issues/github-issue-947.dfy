// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/947): programs that gave wrong results or crashed in JavaScript.
// Every value printed is asserted first, or follows from the comment beside it.

// A map comprehension that gave the same key more than once kept all copies
method Maps() {
  var m := map x | x in [1, 2, 1] :: x := x + 1;
  assert m == map[1 := 2, 2 := 3];
  print |m|, " ", m == map[1 := 2, 2 := 3], " ", |m.Keys|, "\n"; // 2 true 2
  var pairs := map p | p in [(1, 2), (1, 2)] :: p := "a";
  assert pairs == map[(1, 2) := "a"];
  print |pairs|, " ", pairs == map[(1, 2) := "a"], "\n"; // 1 true
  // Control: no key is given twice
  var n := map x | x in [1, 2, 3] :: x + 1 := x;
  assert n == map[2 := 1, 3 := 2, 4 := 3];
  print |n|, " ", n[2], n[3], n[4], "\n"; // 3 123
}

// The characters from U+E000 to U+DFFFF were left out
method Characters() {
  var c := '\U{E000}';
  assert exists d: char {:nowarn} :: d as int == 0xE000 by { assert c as int == 0xE000; }
  print exists d: char {:nowarn} :: d as int == 0xE000, "\n"; // true
  var boundary := set d: char {:nowarn} | 0xD7FE <= d as int <= 0xE001 :: d as int;
  print |boundary|, " ", 0xE000 in boundary, "\n"; // 4 true: U+D7FE, U+D7FF, U+E000, U+E001
  // Control: outside the characters that were left out
  print exists d: char {:nowarn} :: d as int == 0x10FFFF, " ", exists d: char {:nowarn} :: d as int == 0x110000, "\n"; // true false
}

// Long sequences exhausted the stack
method LongSequences() {
  var n := 200000;
  var s := seq(n, i => i);
  var t := s + s;
  assert |t| == 2 * n && t[n + 1] == 1;
  print |t|, " ", t[n + 1], "\n"; // 400000 1
  var u := t + [7];
  assert u[2 * n] == 7;
  print u[2 * n], "\n"; // 7
  var a := new int[n](i => i);
  assert a[..][n - 1] == n - 1 && a[1..][0] == 1 && a[..n - 1][n - 2] == n - 2 && a[1..n - 1][0] == 1;
  print a[..][n - 1], " ", a[1..][0], " ", a[..n - 1][n - 2], " ", a[1..n - 1][0], "\n"; // 199999 1 199998 1
  // Controls
  assert [1, 2] + [] + [3] == [1, 2, 3];
  print [1, 2] + [] + [3], " ", |[[]] + [[1], []]|, "\n"; // [1, 2, 3] 3
}

method Main() {
  Maps();
  Characters();
  LongSequences();
}
