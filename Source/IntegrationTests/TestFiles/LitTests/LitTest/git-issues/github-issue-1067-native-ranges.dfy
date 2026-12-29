// RUN: %testDafnyForEachCompiler "%s"

// The compiled code for a range over a newtype must use every bound that the range gives. It used the bounds of the type
// alone, unless both bounds were literals, so each of these loops ran through up to 2^64 values.

newtype u8 = x: int | 0 <= x < 0x100
newtype i8 = x: int | -0x80 <= x < 0x80
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
newtype big = x: int | 0 <= x < 0x1_0000_0000_0000_0000_0000_0000

const Max: u64 := 0xFFFF_FFFF_FFFF_FFFF
const MaxI: i64 := 0x7FFF_FFFF_FFFF_FFFF
const MinI: i64 := -0x8000_0000_0000_0000

class Box {
  var count: u64
  const limit: u64
  constructor (n: u64)
    ensures count == n && limit == n
  {
    count, limit := n, n;
  }
}

function Twice(n: u64): u64
  requires n < 100
{
  2 * n
}

function Three(): u64 { 3 }

// Prints whether the sets are equal, since the order in which a set is printed depends on the target language
method Same<T(==)>(actual: set<T>, expected: set<T>) {
  if actual == expected {
    print "ok\n";
  } else {
    print "got ", actual, ", expected ", expected, "\n";
  }
}

method Main() {
  Statements(4);
  Ends();
  Empty(5, 3);
  var box := new Box(3);
  Forms(box, [7, 8, 9]);
  Several(3, 5, [1, 2, 3, 4]);
  Dependent(4);
  MayFail(0, 4);
  MayFail(3, 40);
  Strings();
  Collections(3);
  SuchThat(0xFFFF_FFFF_FFFF_FFF0, -5);
  Quantifiers(3);
}

method Statements(n: u64)
  requires n == 4
{
  var a := new u64[n];
  forall i | 0 <= i < n {
    a[i] := i;
  }
  print a[..], "\n";
  forall i | 1 <= i <= n - 1 {
    a[i] := a[i - 1];
  }
  print a[..], "\n";
  var m := new u64[n, 3];
  forall i, j | 0 <= i < n && 0 <= j < 3 {
    m[i, j] := 10 * i + j;
  }
  print m[3, 2], " ", m[0, 1], "\n";
  forall i: u64, j: u64 | 0 <= i < j < n && j < 3 {
    m[i, j] := 99;
  }
  print m[0, 1], " ", m[1, 1], " ", m[1, 2], " ", m[0, 2], "\n";
}

// "x <= Max" gives the exclusive bound "Max + 1", which is not a "u64"
method Ends() {
  var top, low, high := Max, MinI, MaxI;
  Same<u64>(set x: u64 {:nowarn} | top - 1 <= x <= top :: x, {0xFFFF_FFFF_FFFF_FFFE, 0xFFFF_FFFF_FFFF_FFFF});
  print set x: u64 {:nowarn} | top <= x :: x, "\n";
  print |set x: u64 {:nowarn} | top < x :: x|, "\n";
  print set x: i64 {:nowarn} | x <= low :: x, "\n";
  print set x: i64 {:nowarn} | high <= x :: x, "\n";
  print |set x: i64 {:nowarn} | x < low|, " ", |set x: i64 {:nowarn} | high < x|, "\n";
  var b: u8, c: i8 := 255, -128;
  print set x: u8 {:nowarn} | b <= x <= b :: x, " ", set x: i8 {:nowarn} | x <= c :: x, "\n";
  var g: big := 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  print set x: big {:nowarn} | g <= x :: x, "\n";
}

method Empty(lo: u64, hi: u64)
  requires hi < lo
{
  print |set x: u64 {:nowarn} | lo <= x < hi|, " ", |map x: u64 {:nowarn} | lo <= x < hi :: x|, " ";
  print forall x: u64 {:nowarn} :: lo <= x < hi ==> x == 0, " ", exists x: u64 {:nowarn} :: lo <= x < hi && x != 0, "\n";
  var a := new u64[2] [8, 9];
  forall i: u64 | lo <= i < hi && i < 2 {
    a[i] := 0;
  }
  print a[..], "\n";
}

method Forms(b: Box, s: seq<int>)
  requires b.count == b.limit == 3 && |s| == 3
{
  var a := new u64[3] [2, 1, 0];
  var three: real := 3.0;
  Same<u64>(set x: u64 {:nowarn} | x < b.count, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < b.limit, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < a[0], {0, 1});
  Same<u64>(set x: u64 {:nowarn} | x < Three(), {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < Twice(1), {0, 1});
  Same<int>(set x: u64 | x as int < |s| :: s[x], {7, 8, 9});
  Same<int>(set x: u64 | x < |s| as u64 :: s[x], {7, 8, 9});
  Same<u64>(set x: u64 | x as int < a.Length :: a[x], {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < three.Floor as u64, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | 10 > x && x > 7, {8, 9});
  Same<u64>(set x: u64 {:nowarn} | !(x >= 2), {0, 1});
  Same<u64>(set x: u64 {:nowarn} | x < 100 && x + 2 < b.count, {0});
  Same<i64>(set x: i64 {:nowarn} | -(b.count as i64) <= x < 0, {-1, -2, -3});
  Same<i64>(set x: i64 {:nowarn} | -9 <= x && 0 <= 2 - x <= b.count as i64, {-1, 0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | b.count / 2 <= x < b.count % 2 + 2, {1, 2});
}

method Several(n: u64, m: u64, s: seq<int>)
  requires n == 3 && m == 5
{
  Same<u64>(set x: u64 {:nowarn} | x < n && x < m, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < m && x < n, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | 1 <= x && n - 2 <= x && x < m && x as int < |s| && x < 100, {1, 2, 3});
  Same<u64>(set x: u64 {:nowarn} | n <= x < m, {3, 4});
  Same<int>(set x: nat {:nowarn} | n as int <= x < m as int, {3, 4});
}

method Dependent(n: u64)
  requires n == 4
{
  print |set x: u64, y: u64 | x < y < n :: (x, y)|, " ";
  print |set x: u64, y: u64 | x < y && y < n :: (x, y)|, " ";
  print |set x: u64, y: u64, z: u64 | x < y < z < n :: (x, y, z)|, " ";
  print |set x: i64, y: i64 | 0 <= y < n as i64 && n as i64 - y <= x < n as i64 :: (x, y)|, " ";
  print |set x: u64, y: u64 | x < n && y <= x :: (x, y)|, " ";
  print |set x: u64, y: u64 | y < n && x < 2 * y :: (x, y)|, " ";
  print |set x: u64, y: u64 | y < n && x < (y + 1) * (y + 1) :: (x, y)|, "\n";
}

// The bounds "100 / k", "Twice(k)", and "s[i]" are defined only where the conjuncts before them hold, for some value of
// the variable, but the range is computed before the conjuncts are checked for each value.
method MayFail(k: u64, n: u64)
  requires n < 50
{
  print |set x: u64 {:nowarn} | x < k && x < 100 / k|, " ", |set x: u64 {:nowarn} | k != 0 && x < 100 / k|, " ";
  print |set x: u64 {:nowarn} | 0 < k <= 3 && x < Twice(k)|, " ";
  var s := if k == 0 then [] else [2, 0, 1];
  print |set i: u64, x: u64 | i as int < |s| && x < s[i] :: (i, x)|, " ";
  print forall x: u64 {:nowarn} :: x < k ==> x < 100 / k ==> x <= 100, " ";
  print exists x: u64 {:nowarn} :: x < k && x < 100 / k && x == 2, " ";
  // The same for "int", where the bound was used without the condition "i != 0"
  print forall i: int, j: int {:nowarn} | 0 <= i < 3 && i != 0 && 0 <= j < 10 / i :: j < 10, " ";
  print exists i: int, j: int {:nowarn} :: 0 <= i < 3 && i != 0 && 10 / i <= j < 7 && j == 6, "\n";
}

// The bounds are constants, and to compute them, a part of a string must not be taken for one of its characters
method Strings() {
  Same<u64>(set x: u64 {:nowarn} | x < |"abcd"[1..3]| as u64, {0, 1});
  Same<u64>(set x: u64 {:nowarn} | x < |"abcd"[1..]| as u64, {0, 1, 2});
  Same<u64>(set x: u64 {:nowarn} | x < |"abcd"[..2]| as u64, {0, 1});
}

method Collections(n: u64)
  requires n == 3
{
  var m := map x: u64 {:nowarn} | x < n :: x + 1;
  print m[0], m[1], m[2], " ", |m|, " ";
  var m' := map x: u64 | 0 < x <= n :: 2 * x := x;
  print m' == map[2 as u64 := 1 as u64, 4 := 2, 6 := 3], "\n";
}

method SuchThat(big: u64, small: i64)
  requires big == 0xFFFF_FFFF_FFFF_FFF0 && small == -5
{
  var x: u64 :| big < x && x % 2 == 1;
  var y: i64 :| small <= y < 0;
  var z: u64, w: u64 :| big <= z < w && w - z == 3;
  var v := var q: u64 :| big + 3 <= q <= big + 3; q;
  print x == 0xFFFF_FFFF_FFFF_FFF1, " ", y, " ", z == big, " ", w - z, " ", v - big, "\n";
}

method Quantifiers(n: u64)
  requires n == 3
{
  print forall x: u64 {:nowarn} :: x < n ==> x <= 2, " ", forall x: u64 {:nowarn} :: x < n ==> x < 2, " ";
  print exists x: u64 {:nowarn} :: x < n && x == 2, " ", exists x: u64 {:nowarn} :: x < n && x == 3, " ";
  print forall x: u64, y: u64 {:nowarn} :: x < y < n ==> x + y <= 3, " ";
  print forall x: u64 | x < n :: exists y: u64 {:nowarn} | y <= x :: x + y == 2 * x, "\n";
}
