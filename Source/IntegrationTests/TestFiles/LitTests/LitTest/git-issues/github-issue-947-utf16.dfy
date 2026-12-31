// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s" -- --allow-deprecation --unicode-char:false

// Regression (https://github.com/erniecohen/dafny/issues/947): in JavaScript, a comprehension over the characters of a string
// crashed. The characters are UTF-16 code units, so the last string has two characters outside of ASCII.

method Main() {
  var s := "hello";
  var t := set c | c in s;
  print |t|, " ", 'l' in t, " ", 'z' in t, "\n"; // 4 true false
  var m := map c | c in s :: 1;
  print |m|, " ", 'h' in m, "\n"; // 4 true
  assert forall c :: c in s ==> c != 'z';
  print forall c :: c in s ==> c != 'z', " ", exists c :: c in s && c == 'l', "\n"; // true true
  var ms := multiset(s);
  assert ms['l'] == 2 && |ms| == 5 by { assert s == ['h', 'e', 'l', 'l', 'o']; }
  print ms['l'], " ", |ms|, "\n"; // 2 5
  var u := "a\uD83D\uDE00";
  assert |u| == 3;
  print |u|, " ", |set c | c in u|, " ", |multiset(u)|, " ", '\uD83D' in multiset(u), "\n"; // 3 3 3 true
  // Controls: sequences of characters that are not strings in JavaScript
  var a := new char[3] ['x', 'y', 'x'];
  print |set c | c in a[..]|, " ", multiset(a[..])['x'], " ", |set c | c in s + a[..]|, "\n"; // 2 2 6
}
