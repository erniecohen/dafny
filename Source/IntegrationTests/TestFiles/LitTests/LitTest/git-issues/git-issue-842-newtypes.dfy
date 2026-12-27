// RUN: %run --target cs --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %run --target cs --type-system-refresh --general-newtypes --extended-newtype-bases "%s" >> "%t"
// RUN: %run --target py --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes "%S/Inputs/git-issue-842-newtypes-negative.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/842): compiled C# compared newtypes based on
// collections by reference.  Every value printed must be "true": each is asserted first, so the verifier
// proves it.  See also git-issue-6711.dfy.

newtype Str = s: string | |s| <= 16
newtype Ints = s: seq<int> | |s| <= 16
newtype Bag = m: multiset<int> | |m| <= 16
newtype Table = m: map<int, int> | |m| <= 16
type ShortStr = s: Str | |s| <= 8

// Controls: these are still compared with the operators of their C# types
newtype Byte = x: int | 0 <= x < 256
newtype Big = x: int | 0 <= x
newtype Real = r: real | 0.0 <= r
newtype Flag = b: bool | true
newtype Letter = c: char | 'A' <= c <= 'Z'
newtype Wide = b: bv100 | true

datatype One = One(s: Str)
datatype All = All(s: Str, i: Ints, b: Bag, t: Table, u: ShortStr)
datatype Basic = Basic(byte: Byte, big: Big, r: Real, f: Flag, c: Letter, w: Wide)
datatype Poly<T> = Poly(t: T, n: int)

method Main() {
  var s: Str := "ab";
  var s': Str := ("a" + "b") as Str;
  var i: Ints := [1, 2];
  var i': Ints := ([1] + [2]) as Ints;
  var b: Bag := multiset{1, 1};
  var b': Bag := (multiset{1} + multiset{1}) as Bag;
  var t: Table := map[1 := 2];
  var t': Table := (map[1 := 3][1 := 2]) as Table;

  assert One(s) == One(s') && !(One(s) != One(s')) && One(s) != One("ac");
  print One(s) == One(s'), " ", !(One(s) != One(s')), " ", One(s) != One("ac"), "\n";

  var all, all' := All(s, i, b, t, s as ShortStr), All(s', i', b', t', s' as ShortStr);
  assert all == all' && all' in {all} && all' in map[all := 1] && all != all'.(i := [1, 3]);
  print all == all', " ", all' in {all}, " ", all' in map[all := 1], " ", all != all'.(i := [1, 3]), "\n";

  assert Poly(s, 1) == Poly(s', 1) && Poly(s, 1) != Poly(s', 2);
  print Poly(s, 1) == Poly(s', 1), " ", Poly(s, 1) != Poly(s', 2), "\n";

  var c, c' := Basic(200, 5, 0.5, true, 'A', 7), Basic(100 + 100, 2 + 3, 0.25 + 0.25, !false, 'A', 3 + 4);
  assert c == c' && c != c'.(big := 6) && c != c'.(w := 8) && c != c'.(c := 'B');
  print c == c', " ", c != c'.(big := 6), " ", c != c'.(w := 8), " ", c != c'.(c := 'B'), "\n";
}
