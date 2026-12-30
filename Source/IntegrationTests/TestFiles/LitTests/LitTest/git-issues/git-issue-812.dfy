// RUN: %run --target cs --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %run --target py "%s" >> "%t"
// RUN: %run --target cs --legacy-default-values "%s" >> "%t"
// RUN: %run --target py --legacy-default-values "%s" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/git-issue-812-negative.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/812): a subset type or newtype without a
// "witness" clause got the witness of its base type as its default value in compiled code, although the
// verifier checks that the zero of its ancestor type satisfies the constraint.  Each line printed must say
// "true".  The hidden --legacy-default-values restores the old rule, under which some say "false".  The
// verifier still checks the zero (Inputs/git-issue-812-negative.dfy).  See also git-issue-6789.dfy.

type S = x: int | x >= 0 witness 5
type T = s: S | s != 5
newtype Letter = c: char | 'A' <= c <= 'Z'
type Few = s: seq<int> | |s| <= 1 witness [7]
type None = f: Few | f == []

// Controls: a type with a witness keeps it, and a type whose base has no witness keeps its zero
type U = s: S | s != 0 witness 9
type V = x: int | x < 5

predicate IsDefaultT(t: int) { t >= 0 && t != 5 }
predicate IsLetter(c: char) { 'A' <= c <= 'Z' }

method Main() {
  var t := new T[1];
  assert IsDefaultT(t[0]);
  print "T ", IsDefaultT(t[0]), "\n";

  var letter := new Letter[1];
  assert IsLetter(letter[0] as char);
  print "Letter ", IsLetter(letter[0] as char), "\n";

  var none := new None[1];
  assert none[0] == [];
  print "None ", none[0] == [], "\n";

  var u := new U[1];
  assert u[0] != 0;
  print "U ", u[0] != 0, " ", u[0], "\n";

  var v := new V[1];
  assert v[0] < 5;
  print "V ", v[0] < 5, " ", v[0], "\n";
}
