// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/929): in C# and Java, equal reals that are stored as different
// fractions had different hash codes, so collections took them for different elements. Every value printed is asserted first.

datatype Wrapper = Wrapper(r: real)

method Main() {
  var a := 0.5;
  var b := 1.0 / 2.0;
  assert a == b;
  var s := {a, b};
  assert s == {a} && |s| == 1;
  print |s|, "\n";
  var m := map[a := 1];
  assert b in m;
  print b in m, "\n";
  assert multiset{a, b}[a] == 2;
  print multiset{a, b}[a], " ", multiset{a} == multiset{b}, "\n";
  assert {Wrapper(a)} == {Wrapper(b)} && {[a]} == {[b]};
  print {Wrapper(a)} == {Wrapper(b)}, " ", {[a]} == {[b]}, "\n";

  // zero, one and negative values
  var zero := a - b;
  assert {zero, 0.0, 0.0 / 3.0} == {0.0} && |{zero, 0.0}| == 1;
  print |{zero, 0.0, 0.0 / 3.0}|, "\n";
  var one := 3.0 / 3.0;
  assert {one, 1.0, a + b} == {1.0};
  print |{one, 1.0, a + b}|, "\n";
  var c := -1.5;
  var d := 3.0 / -2.0;
  assert c == d && {c, d} == {c};
  print |{c, d}|, "\n";

  // control: different reals stay different
  assert |{a, one, c, zero}| == 4 && -a !in m;
  print |{a, one, c, zero}|, " ", -a in m, "\n";
}
