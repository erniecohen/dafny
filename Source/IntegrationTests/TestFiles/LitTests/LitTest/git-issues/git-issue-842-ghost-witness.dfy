// RUN: %run --target cs --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %run --target cs --type-system-refresh --general-newtypes --extended-newtype-bases "%s" >> "%t"
// RUN: %run --target py --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes "%S/Inputs/git-issue-842-ghost-witness-negative.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/842): for a newtype with a "ghost witness", compiled
// code took the default value from a "Witness" member that is declared only for a compiled witness.  No
// verified program can read that default (Inputs/git-issue-842-ghost-witness-negative.dfy).  See also
// comp/GhostWitness.dfy and comp/GhostWitness-cpp.dfy.

newtype Pos = x: int | 0 < x ghost witness 1
newtype Small = x: int | 3 <= x < 100 ghost witness 7
newtype Str = s: string | |s| > 0 ghost witness "a"
type Yes = b: bool | b ghost witness true
type NotFive = p: Pos | p != 5 ghost witness 1

// Control: a compiled witness is still the default
newtype Seven = x: int | 3 <= x < 100 witness 7

datatype Box<T> = Box(t: T)

class Holder<T(==)> {
  var s: set<T>
  constructor(t: T) { s := {t}; }
}

method Copy<T>(a: T) returns (b: T) {
  var c: T := a;
  b := c;
}

method Main() {
  var p: Pos := 3;
  var q: NotFive := 4;
  var y: Yes := true;
  var s: Small := 9;
  var t: Str := "zz";
  print p, " ", q, " ", y, " ", s, " ", t, " ", Box(p), "\n";
  var h := new Holder<Yes>(y);
  var k := new Holder<Small>(s);
  var r := Copy<Yes>(y);
  var a := new Small[2](i => 5);
  print h.s, " ", k.s, " ", r, " ", a[1], "\n";
  var d := new Seven[1];
  print d[0], "\n";
}
