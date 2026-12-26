// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s" -- --allow-deprecation --unicode-char:false

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, equal strings had different hash codes, so that a
// string from an array was not found in a set or map with an equal string literal.

method Main() {
  var a := new char[3] ['a', 'b', 'c'];
  var s := a[..];
  assert s == "abc";
  var t, m := {"abc"}, map["abc" := 1];
  assert s in t && {s} == t && s in m && |{s, "abc"}| == 1 by { assert {s, "abc"} == {s}; }
  print s in t, " ", {s} == t, " ", s in m, " ", |{s, "abc"}|, "\n";
  var u := "ab" + "c";
  assert u == "abc" && multiset{s, "abc"}[u] == 2;
  print u in m, " ", multiset{s, "abc"}[u], "\n";
  // Controls
  assert a[..2] == "ab";
  print a[..2] in t, " ", "abd" in m, " ", s == "abc", "\n";
}
