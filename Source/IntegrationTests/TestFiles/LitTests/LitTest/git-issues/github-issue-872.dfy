// RUN: %verify --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --target cs "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --target py "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A cardinality |s| and a multiplicity m[x] can be used where an integer newtype is expected. If the newtype has a native
// representation, the compiled code has to convert the value.

newtype u8 = x: int | 0 <= x < 256
newtype i16 = x: int | -0x8000 <= x < 0x8000
newtype u32 = x: int | 0 <= x < 0x1_0000_0000
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype Natural = x: int | 0 <= x

datatype Wrapper<T> = Wrapper(value: T)
datatype ByteWrapper = ByteWrapper(byte: u8)
datatype Triple<T> = Triple(first: u8, second: T, third: Natural)

class Cell {
  var byte: u8
  var natural: Natural
  constructor (byte: u8) {
    this.byte := byte;
    natural := 0;
  }
}

function Id(u: u8): u8 { u }
function IdNatural(n: Natural): Natural { n }

// ----- cardinalities

method Cardinalities(s: set<int>, m: multiset<int>, p: map<int, int>, q: seq<int>, t: string)
  requires |s| < 100 && |m| < 100 && |p| < 100 && |q| < 100 && |t| < 100
{
  var s8: u8, s16: i16, s32: u32, s64: i64, sn: Natural := |s|, |s|, |s|, |s|, |s|;
  print s8, " ", s16, " ", s32, " ", s64, " ", sn, "\n";
  var m8: u8, m16: i16, m32: u32, m64: i64, mn: Natural := |m|, |m|, |m|, |m|, |m|;
  print m8, " ", m16, " ", m32, " ", m64, " ", mn, "\n";
  var p8: u8, p16: i16, p32: u32, p64: i64, pn: Natural := |p|, |p|, |p|, |p|, |p|;
  print p8, " ", p16, " ", p32, " ", p64, " ", pn, "\n";
  var q8: u8, q16: i16, q32: u32, q64: i64, qn: Natural := |q|, |q|, |q|, |q|, |q|;
  print q8, " ", q16, " ", q32, " ", q64, " ", qn, "\n";
  var t8: u8, t16: i16, t32: u32, t64: i64, tn: Natural := |t|, |t|, |t|, |t|, |t|;
  print t8, " ", t16, " ", t32, " ", t64, " ", tn, "\n";

  print Id(|s|), " ", IdNatural(|m|), " ", |p| + s8, " ", |q| == s8, " ", |t| < s8, " ", |m| as u8, "\n";
}

// ----- multiplicities

const Constant: u8 := multiset{1, 1}[1]

function Byte(m: multiset<int>): u8 requires m[1] < 256 { m[1] }

function Unbounded(m: multiset<int>): Natural { m[1] }

function Default(m: multiset<int>, u: u8 := if m[1] < 5 then m[1] else 5): u8 { u }

function Match(m: multiset<int>, w: Wrapper<bool>, b: bool): u8
  requires m[1] < 100
{
  match w
  case Wrapper(true) => m[1]
  case Wrapper(false) => if b then m[1] else 77
}

function Sum(m: multiset<int>, n: nat): Natural {
  if n == 0 then m[1] else m[1] + Sum(m, n - 1)
}

method Return(m: multiset<int>) returns (a: u8, b: i64)
  requires m[1] < 100
{
  return m[1], m[1];
}

method Contexts(m: multiset<int>, v: u8, b: bool)
  requires m[1] < 100 && m[2] < 100
{
  var m8: u8, m16: i16, m32: u32, m64: i64, mn: Natural := m[1], m[1], m[1], m[1], m[1];
  print m8, " ", m16, " ", m32, " ", m64, " ", mn, "\n";

  var r0, r1 := Return(m);
  print Id(m[1]), " ", IdNatural(m[1]), " ", Byte(m), " ", Unbounded(m), " ", Default(m), " ", r0, " ", r1, " ", Constant, "\n";
  print Match(m, Wrapper(true), b), " ", Match(m, Wrapper(false), b), " ", Sum(m, 3), "\n";

  var c := new Cell(m[1]);
  c.natural := m[1];
  var a := new u8[2](_ => 0);
  a[1] := m[1];
  var w: Wrapper<u8> := Wrapper(m[1]);
  var t := Triple(m[1], true, m[1]);
  print c.byte, " ", c.natural, " ", a[..], " ", w, " ", t, " ", t.(first := m[2]), "\n";
  var bw := ByteWrapper(m[1]);
  print bw, " ", bw.(byte := m[2]), "\n";

  var elements: seq<u8>, unique: set<u8>, bag: multiset<u8> := [m[1], v], {m[1]}, multiset{m[1], v};
  var domain: map<u8, bool>, range: map<bool, u8> := map[m[1] := true], map[true := m[1]];
  print elements, " ", unique, " ", |bag|, " ", bag[3 := 4][3], " ", domain, " ", range, "\n";
  var both: set<u8> := {m[1], v};
  print |both|, " ", m[1] in both, " ", v in both, " ", |map[m[1] := v, v := m[1]]|, "\n";

  var x: u8 := var y: u8 := m[1]; y;
  var q: seq<u8> := [v, v][1 := m[1]];
  var f := (u: u8) => u;
  print x, " ", q, " ", f(m[1]), " ", Id(if b then m[1] else v), " ", Id(match b case true => m[1] case false => v), " ",
    Id(var z: u8 := m[1]; z), "\n";

  // The functions have result type nat
  var g: int -> u8 := _ => m[1];
  var s: seq<u8> := seq(2, _ => m[1]);
  print g(0), " ", s, "\n";
}

method Arithmetic(m: multiset<int>, v: u8, n: Natural)
  requires 0 < m[1] < 20 && 0 < v < 10
{
  var plus: u8, minus: u8, times: u8, div: u8, mod: u8 := m[1] + v, m[1] - 1, v * m[1], m[1] / v, m[1] % v;
  print plus, " ", minus, " ", times, " ", div, " ", mod, "\n";
  var big: Natural := m[1] + n;
  var i: u8 := 0;
  while i < m[1] {
    i := i + 1;
  }
  print big, " ", i;
  for j: u8 := 0 to m[1] {
    print " ", j;
  }
  for j: u8 := m[1] downto 0 {
    print " ", j;
  }
  var a := new u8[20](_ => 7);
  forall k: u8 | 0 <= k < m[1] {
    a[k] := k;
  }
  print " ", a[..4], "\n";
}

// The multiplicity need not fit the newtype in a comparison, or in an operand of a division
method Compare(m: multiset<int>, v: u8, n: Natural) {
  print m[1] == v, " ", m[1] != v, " ", m[1] < v, " ", m[1] <= v, " ", v < m[1], " ", v <= m[1], " ", m[1] == n, " ", n < m[1], "\n";
  if m[1] < 1000 {
    var quotient: u8 := m[1] / 4;
    print quotient, "\n";
  }
}

method Main() {
  Cardinalities({1, 2, 3}, multiset{1, 1, 2, 2}, map[1 := 2, 3 := 4], [1, 2, 3, 4, 5], "abcdef");
  var m := multiset{1, 1, 1, 2};
  Contexts(m, 9, true);
  Contexts(m, 9, false);
  Arithmetic(m, 2, 5);
  Compare(m, 3, 3);
  Compare(m, 4, 2);
  Compare(m[1 := 259], 3, 3);
}
