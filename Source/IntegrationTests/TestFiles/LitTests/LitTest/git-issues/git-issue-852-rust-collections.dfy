// RUN: %run --target cs --type-system-refresh --general-newtypes --enforce-determinism --solver-path "%review-z3" "%s" > "%t.cs.out"
// RUN: %run --target rs --type-system-refresh --general-newtypes --enforce-determinism --solver-path "%review-z3" "%s" > "%t.rs.out"
// RUN: %diff "%t.cs.out" "%t.rs.out"
// RUN: %diff "%s.expect" "%t.rs.out"
// RUN: %sed 's/^newtype ([A-Z])/newtype {:rust_erased false} $1/' "%s" > "%t-wrapped.dfy"
// RUN: %run --target cs --type-system-refresh --general-newtypes --enforce-determinism --solver-path "%review-z3" "%t-wrapped.dfy" > "%t.wrapped.cs.out"
// RUN: %run --target rs --type-system-refresh --general-newtypes --enforce-determinism --solver-path "%review-z3" "%t-wrapped.dfy" > "%t.wrapped.rs.out"
// RUN: %diff "%t.wrapped.cs.out" "%t.wrapped.rs.out"
// RUN: %diff "%s.expect" "%t.wrapped.rs.out"

// Each unordered collection is printed with one distinct element so its order is deterministic.
type IntSet = set<int>
newtype SmallSet = s: IntSet | |s| <= 8
newtype {:rust_erased false} NestedSet = s: SmallSet | |s| <= 6
newtype InfiniteSet = iset<int>
newtype SmallBag = s: multiset<int> | |s| <= 8
newtype SmallMap = m: map<int, int> | |m| <= 8
newtype SmallSeq<T> = s: seq<T> | |s| <= 8
newtype SmallString = s: string | |s| <= 8

function Identity<T>(x: T): T { x }

method Main() {
  var s: SmallSet := {1};
  var sBase := s as IntSet;
  var s2 := ({1, 2} as IntSet) as SmallSet;
  var nested := s as NestedSet;
  var nested2 := s2 as NestedSet;
  expect sBase == {1} && s2 != s && 1 in nested && 2 !in nested;
  expect nested as SmallSet == s && nested < nested2 && nested + nested2 == nested2;
  expect s < s2 && s2 >= s && !(s2 <= s);
  expect s + s2 == s2 && s2 - s == {2} && s * s2 == s;
  var sKeys := map[s := 10, s2 := 20];
  expect sKeys[sBase as SmallSet] == 10 && |Identity(nested)| == 1;
  print nested, "\n";

  var i: InfiniteSet := iset{1};
  var iBase := i as iset<int>;
  var i2 := iset{1, 2} as InfiniteSet;
  expect iBase == iset{1} && 1 in i && 2 !in i && i < i2 && i2 != i;
  expect i + i2 == i2 && i2 - i == iset{2} && i * i2 == i;
  var iKeys := map[i := 10, i2 := 20];
  expect iKeys[iBase as InfiniteSet] == 10 && Identity(i) == i;
  print i, "\n";

  var b: SmallBag := multiset{1};
  var formed: SmallBag := multiset([1]);
  var bBase := b as multiset<int>;
  var b2 := multiset{1, 1} as SmallBag;
  expect bBase == multiset{1} && formed == b && b2 != b && 1 in b && 2 !in b;
  expect b < b2 && b2 >= b && !(b2 <= b) && b2[1] == 2;
  var updatedBag := b[1 := 2];
  expect updatedBag == b2 && b2 - b == b && b * b2 == b && b + b == b2;
  var bKeys := map[b := 10, b2 := 20];
  expect bKeys[bBase as SmallBag] == 10 && |Identity(b)| == 1;
  print b, "\n";

  var m: SmallMap := map[1 := 2];
  var mBase := m as map<int, int>;
  var m2 := map[1 := 3] as SmallMap;
  expect mBase == map[1 := 2] && m2 != m && 1 in m && 2 !in m;
  expect m[1] == 2 && m[1 := 3] == m2 && m + m2 == m2 && m - {1} == map[];
  var mKeys := map[m := 10, m2 := 20];
  expect mKeys[mBase as SmallMap] == 10 && |Identity(m)| == 1;
  print m, "\n";

  var q: SmallSeq<int> := [1, 2];
  var constructed: SmallSeq<int> := seq(2, i => i + 1);
  var qBase := q as seq<int>;
  var q2 := [1, 3] as SmallSeq<int>;
  expect qBase == [1, 2] && constructed == q && q2 != q && 1 in q && 3 !in q;
  expect q[0] == 1 && q[..1] == [1] && q[1..] == [2] && q[0..2] == q && q[..] == q;
  expect q[1 := 3] == q2 && q + q2 == [1, 2, 1, 3];
  expect ([1] as SmallSeq<int>) < q && q <= q && !(q < q2);
  var qKeys := map[q := 10, q2 := 20];
  expect qKeys[qBase as SmallSeq<int>] == 10 && |Identity(q)| == 2;
  print q, "\n";

  var t: SmallString := "ab";
  var tBase := t as string;
  var t2 := "ac" as SmallString;
  expect tBase == "ab" && t2 != t && 'a' in t && 'c' !in t;
  expect t[0] == 'a' && t[..1] == "a" && t[1..] == "b" && t[0..2] == t && t[..] == t;
  expect t[1 := 'c'] == t2 && t + t2 == "abac";
  expect ("a" as SmallString) < t && t <= t && !(t < t2);
  var tKeys := map[t := 10, t2 := 20];
  expect tKeys[tBase as SmallString] == 10 && |Identity(t)| == 2;
  print t, "\n";
}
