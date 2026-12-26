// RUN: %testDafnyForEachCompiler "%s"

// If the bound variable has a type like set<Pos>, but its values come from a collection of values of type set<int>, then the
// compiled code tests the elements.

type Pos = x: int | x > 0 witness 1
type Small = x: Pos | x < 10 witness 1
type SPos = s: seq<Pos> | |s| > 0 && 10 as int / s[0] as int > 1 witness [1]
type Late = s: seq<int> | forall x: seq<Later> | x in [s] :: |x| > 0 witness [1, -1]
type Later = x: int | x >= 0
type Below<T(==)> = s: set<T> | |s| < 2 witness {}

function Pick(s: set<set<int>>): set<int>
  requires s == {{0}, {3}}
{
  assert {3} in s;
  assert forall x: set<Pos> | x in s :: x == {3} by {
    forall x: set<Pos> | x in s ensures x == {3} { if x == {0} { assert 0 in x; } }
  }
  var x: set<Pos> :| x in s; x
}

class Cl {
  const q: seq<seq<int>> := [[0], [5], [20], []]
  method M(a: array<int>) modifies a requires a.Length == 30 {
    forall x: seq<Pos> | x in q && |x| == 1 && x[0] < a.Length { a[x[0]] := 7; }
  }
}

method FromIssue() {
  var s: set<set<int>> := {{0}, {1}};
  var t := set y: set<Pos> | y in s;
  assert forall y <- t, i <- y :: i > 0;
  assert {0} !in t;
  print {0} in t, "\n";
  var q: set<seq<int>> := {[0], [1]};
  var b := exists y: seq<Pos> :: y in q && |y| == 1 && y[0] == 0;
  assert !b;
  print b, "\n";
  var p: set<(int, int)> := {(0, 1)};
  var z := set y: (Pos, int) | y in p :: y.0;
  assert 0 !in z;
  print 0 in z, "\n";
}

method Main() {
  FromIssue();
  var ss: set<set<int>> := {{0}, {1}, {2, 12}, {}};
  print |set y: set<Pos> | y in ss|, " ", |set y: set<Small> | y in ss|, " ", |set y: Below<Pos> | y in ss|, "\n"; // 3 2 2
  var qq: set<seq<int>> := {[0], [1], [20], [], [2, 0]};
  print |set y: seq<Pos> | y in qq|, " ", |set y: SPos | y in qq|, "\n"; // 3 1
  print exists y: seq<Pos> :: y in qq && |y| == 1 && y[0] == 0, " ", forall y: seq<Pos> | y in qq :: 0 !in y, "\n"; // false true
  var mm: set<multiset<int>> := {multiset{0, 1}, multiset{1, 1}};
  print set y: multiset<Pos> | y in mm, "\n";
  var kk: set<map<int, int>> := {map[0 := 1], map[1 := 0], map[1 := 2]};
  print set y: map<Pos, Pos> | y in kk, " ", |set y: map<int, Pos> | y in kk|, " ", |set y: map<Pos, int> | y in kk|, "\n"; // 1, 2, 2
  var tt: set<(int, (int, seq<int>))> := {(0, (1, [1])), (1, (0, [1])), (1, (1, [0])), (1, (1, [1]))};
  print set y: (Pos, (Pos, seq<Pos>)) | y in tt, "\n";
  var n: set<set<seq<int>>> := {{[0]}, {[1]}, {[1], [0]}};
  print set y: set<seq<Pos>> | y in n, "\n";
  var i: set<int> := {1, -1};
  print exists x: set<Pos> {:trigger |x|} :: x == i, " ", |set x: set<Pos> | x <= i|, "\n"; // false 2
  var m := map y: seq<Pos> | y in qq :: |y|;
  print |m|, "\n"; // 3
  print Pick({{0}, {3}}), "\n";
  var w: set<Pos> :| w in {{0}, {4}}; print w, "\n";
  var c := new Cl; var a := new int[30](_ => 1); c.M(a); print a[0], a[5], a[20], a[1], "\n"; // 1771
  var ll: seq<seq<int>> := [[1], [-1], [], [2, 3]]; print |set l: Late | l in ll|, "\n";
}
