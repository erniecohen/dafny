// RUN: %baredafny run --target=rs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// github-issue-872.dfy for Rust, without the parts that the Rust target does not support

newtype u8 = x: int | 0 <= x < 256
newtype Natural = x: int | 0 <= x

datatype Pair = Pair(first: u8, second: Natural)

function Id(u: u8): u8 { u }

method Test(s: set<int>, m: multiset<int>, v: u8, b: bool)
  requires |s| < 100 && |m| < 100 && 0 < m[1] < 100 && 0 < v < 100
{
  var c0: u8, c1: Natural, c2: u8, c3: Natural := |s|, |s|, |m|, |m|;
  print c0, " ", c1, " ", c2, " ", c3, " ", Id(|m|), "\n";

  var m0: u8, m1: Natural := m[1], m[1];
  var p := Pair(m[1], m[1]);
  var q: seq<u8> := [v, v][1 := m[1]];
  print m0, " ", m1, " ", p, " ", p.(first := m[2]), " ", q, "\n";
  print Id(m[1]), " ", Id(if b then m[1] else v), " ", Id(match b case true => m[1] case false => v), " ",
    Id(var z: u8 := m[1]; z), "\n";

  var plus: u8, minus: u8, div: u8 := m[1] + v, m[1] - 1, m[1] / v;
  print plus, " ", minus, " ", div, " ", m[1] == v, " ", m[1] < v, " ", v <= m[1];
  for j: u8 := 0 to m[1] {
    print " ", j;
  }
  print "\n";
}

method Main() {
  Test({5, 6, 7}, multiset{1, 1, 2}, 3, true);
  Test({5, 6, 7}, multiset{1, 1, 1}, 3, false);
}
