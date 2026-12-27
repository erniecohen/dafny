// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

newtype I64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype U8 = x: int | 0 <= x < 256

method Check(b: bool)
  requires b
{
  expect b;
}

method Sequences() {
  var m := multiset{1, 1, 2};
  var oneValue: I64 := 1;
  var twoValue: I64 := 2;
  var s: seq<I64> := [1];
  var c: seq<I64> := [m[1]] + s;
  var d: seq<I64> := s + [m[1]];
  var two: seq<I64> := [2];
  Check(c == [2, 1] && d == [1, 2]);
  Check([m[1]] == two && two == [m[1]] && [m[2]] != two && two != [m[2]]);
  Check([m[1]] < c && two < [m[1], m[2]] && [m[1]] <= two && two <= [m[1]]);
  Check(m[1] in two && twoValue in [m[1], twoValue] && m[2] !in two && oneValue !in [m[1], twoValue]);
}

method Sets() {
  var m := multiset{1, 1, 2};
  var oneValue: I64 := 1;
  var twoValue: I64 := 2;
  var a: set<I64> := {2};
  var b: set<I64> := {2, 5};
  var u: set<I64> := {m[1]} + {5};
  var v: set<I64> := b + {m[2]};
  Check(u == b && v == {1, 2, 5});
  var removedOnLeft: set<I64> := {m[1], twoValue} - a;
  Check(removedOnLeft == {} && b - {m[1], twoValue} == {5});
  Check({m[1], m[2]} * b == a && b * {m[1], m[2]} == a);
  Check({m[1]} == a && a == {m[1]} && {m[2]} != a && a != {m[2]});
  Check({m[1]} < b && a < {m[1], m[2]} && {m[1]} <= a && a <= {m[1]});
  Check(b > {m[1]} && {m[1], m[2]} > a && a >= {m[1]} && {m[1]} >= a);
  Check({m[2]} !! a && a !! {m[2]} && !({m[1]} !! a));
  Check(m[1] in a && twoValue in {m[1], twoValue} && m[2] !in a && oneValue !in {m[1], twoValue});
}

method Multisets() {
  var m := multiset{1, 1, 2};
  var oneValue: I64 := 1;
  var twoValue: I64 := 2;
  // Use displays on both sides as well as stored native operands.
  var bag: multiset<I64> := multiset{2};
  var bags: multiset<I64> := multiset{2, 2};
  var joined: multiset<I64> := multiset{m[1]} + bags;
  var reversed: multiset<I64> := bags + multiset{m[1]};
  Check(joined[2] == 3 && reversed == joined);
  Check(multiset{m[1]} - bag == multiset{} && bags - multiset{m[1]} == bag);
  Check(multiset{m[1], m[2]} * bag == bag && bag * multiset{m[1], m[2]} == bag);
  Check(multiset{m[1]} == bag && bag == multiset{m[1]} &&
    multiset{m[2]} != bag && bag != multiset{m[2]});
  Check(multiset{m[1]} < bags && bag < multiset{m[1], m[1]} &&
    multiset{m[1]} <= bag && bag <= multiset{m[1]});
  Check(bags > multiset{m[1]} && multiset{m[1], m[1]} > bag &&
    bag >= multiset{m[1]} && multiset{m[1]} >= bag);
  Check(multiset{m[2]} !! bag && bag !! multiset{m[2]} && !(multiset{m[1]} !! bag));
  Check(m[1] in bag && twoValue in multiset{m[1], twoValue} && m[2] !in bag && oneValue !in multiset{m[1], twoValue});
}

method MapsAndNestedSequences() {
  var m := multiset{1, 1, 2};
  var oneValue: I64 := 1;
  var twoValue: I64 := 2;
  var g: map<int, I64> := map[1 := m[1]] + map[2 := 7];
  var h: map<int, I64> := map[2 := 7] + map[1 := m[1]];
  var one: map<int, I64> := map[1 := 2];
  Check(g == h && g[1] == 2 && h[2] == 7);
  Check(map[1 := m[1]] == one && one == map[1 := m[1]] &&
    map[1 := m[2]] != one && one != map[1 := m[2]]);
  var keyed: map<I64, I64> := map[2 := 2, 3 := 7];
  var key: set<I64> := {2};
  Check(keyed - {m[1], twoValue} == map[3 := 7] && map[m[1] := twoValue, twoValue := twoValue] - key == map[]);
  Check(m[1] in keyed && twoValue in map[m[1] := 7, twoValue := 7] &&
    m[2] !in keyed && oneValue !in map[m[1] := 7, twoValue := 7]);
  var nested: seq<seq<I64>> := [[2]];
  Check([[m[1]]] == nested && nested == [[m[1]]]);
}

method OutsideNativeRange() {
  var m := multiset{1, 1, 2};
  // A comparison or discarded entry may involve a value outside the native carrier.
  var wide := multiset{9}[9 := 257];
  var small: set<U8> := {1};
  var copies: multiset<U8> := multiset{1, 1};
  Check(wide[9] !in small && {wide[9]} !! small && small !! {wide[9]});
  Check(copies[m[2]] == 2 && copies[wide[9]] == 0);
  var empty: set<U8> := {wide[9]} * small;
  var remains: set<U8> := small - {wide[9]};
  var replaced: map<int, U8> := map[1 := wide[9]] + map[1 := 1];
  Check(empty == {} && remains == small && replaced[1] == 1);
}

method Main() {
  Sequences();
  Sets();
  Multisets();
  MapsAndNestedSequences();
  OutsideNativeRange();
  print "collection operators verified at runtime\n";
}
