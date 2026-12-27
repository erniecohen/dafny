// RUN: %run --target cs "%s" > "%t"
// RUN: %run --target py "%s" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/git-issue-842-multisets-negative.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/842): compiled C# kept an entry with multiplicity 0
// after m[x := 0], and its hash code told the multiset from an equal one.  Every value printed must be
// "true": each is asserted first, so the verifier proves it.  See also git-issue-4011.dfy.

class Cell {
  constructor() {}
}

method Main() {
  var m := multiset{1, 2, 2}[2 := 0];
  assert m == multiset{1} && 2 !in m && |m| == 1;
  print m == multiset{1}, " ", 2 !in m, " ", |m| == 1, "\n";
  assert m in {multiset{1}} && multiset{m} == multiset{multiset{1}} && m in map[multiset{1} := 0];
  print m in {multiset{1}}, " ", multiset{m} == multiset{multiset{1}}, " ", m in map[multiset{1} := 0], "\n";

  // An element that is removed, or never there, can be set again
  var n := m[2 := 0][3 := 0][2 := 2];
  assert n == multiset{1, 2, 2} == multiset{2, 1, 2};
  assert n in {multiset{2, 1, 2}};
  print n == multiset{1, 2, 2}, " ", n in {multiset{2, 1, 2}}, "\n";

  // The operators on a multiset with a removed element
  assert m <= multiset{1} && multiset{1} <= m && m + m == multiset{1, 1} && m * multiset{2} == multiset{}
    && m - multiset{1} == multiset{} && m !! multiset{2} && m < multiset{1, 2};
  print m <= multiset{1}, " ", multiset{1} <= m, " ", m + m in {multiset{1, 1}}, " ", m * multiset{2} in {multiset{}},
    " ", m - multiset{1} in {multiset{}}, " ", m !! multiset{2}, " ", m < multiset{1, 2}, "\n";

  // C# keeps the multiplicity of null separately
  var cell := new Cell();
  var o: multiset<Cell?> := multiset{null, cell};
  var o' := o[null := 0];
  assert o' == multiset{cell} && o[cell := 0] == multiset{null};
  print o' in {multiset{cell}}, " ", o[cell := 0] in {multiset{null}}, "\n";

  var rest := multiset{1, 2, 2, 3};
  while rest != multiset{}
    decreases |rest|
  {
    var x :| x in rest;
    rest := rest[x := 0];
  }
  assert rest in {multiset{}};
  print rest in {multiset{}}, "\n";
}
