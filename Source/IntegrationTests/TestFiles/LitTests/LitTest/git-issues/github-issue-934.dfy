// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A shift by the full width of a bit-vector is 0. The generated Rust code panicked, or left the operand unchanged if it
// was compiled in release mode.

newtype N8 = bv8
type Small = x: bv32 | x < 1000
newtype M16 = bv16 {
  function Up(n: nat): M16
    requires n <= 16
  {
    this << n
  }
}
newtype M7 = bv7 {
  function Shifts(): (M7, M7, M7, M7) { (this << 7, this << 1, this >> 1, this >> 7) }
}

const Full: bv8 := 255
const Shifted: bv8 := Full << 8
const ShiftedLess: bv8 := Full << 7

method Shift8(a: bv8, n: nat) returns (l: bv8, r: bv8)
  requires n <= 8
  ensures l == a << n && r == a >> n
  ensures n == 8 ==> l == 0 && r == 0
{
  l, r := a << n, a >> n;
}

method Shift32(a: Small, n: nat) returns (l: bv32, r: bv32)
  requires n <= 32
  ensures l == a << n && r == a >> n
  ensures n == 32 ==> l == 0 && r == 0
{
  l, r := a << n, a >> n;
}

method Shift128(a: bv128, n: bv8) returns (l: bv128, r: bv128)
  requires n <= 128
  ensures l == a << n && r == a >> n
  ensures n == 128 ==> l == 0 && r == 0
{
  l, r := a << n, a >> n;
}

// Control: the width of the Rust type is 8
method Shift7(a: bv7, n: nat) returns (l: bv7, r: bv7)
  requires n <= 7
  ensures l == a << n && r == a >> n
  ensures n == 7 ==> l == 0 && r == 0
{
  l, r := a << n, a >> n;
}

method ShiftNewtype(a: N8, n: nat) returns (l: N8, r: N8)
  requires n <= 8
  ensures l == a << n && r == a >> n
  ensures n == 8 ==> l == 0 && r == 0
{
  l, r := a << n, a >> n;
}

method Constants(a: bv8, b: bv64) returns (r: seq<bv8>, s: seq<bv64>)
  requires a == 255 && b == 0xFFFF_FFFF_FFFF_FFFF
  ensures r == [0, 0, 128, 1, 255] && s == [0, 0, 0x8000_0000_0000_0000, 1]
{
  assert a << 7 == 128 && a >> 7 == 1;
  assert b << 63 == 0x8000_0000_0000_0000 && b >> 63 == 1;
  r := [a << 8, a >> 8, a << 7, a >> 7, a << 0];
  s := [b << 64, b >> 64, b << 63, b >> 63];
}

method LiteralOperand(n: nat) returns (r: bv8, s: bv8)
  requires n == 8
  ensures r == 0 && s == 0
{
  r := 255 << n;
  s := (255 as bv8) >> n;
}

method Main() {
  var l, r := Shift8(255, 8);
  print l, " ", r;
  l, r := Shift8(255, 7);
  print " ", l, " ", r, "\n";
  var l32, r32 := Shift32(999, 32);
  print l32, " ", r32;
  l32, r32 := Shift32(999, 3);
  print " ", l32, " ", r32, "\n";
  var l128, r128 := Shift128(5, 128);
  print l128, " ", r128;
  l128, r128 := Shift128(5, 1);
  print " ", l128, " ", r128, "\n";
  var l7, r7 := Shift7(127, 7);
  print l7, " ", r7;
  l7, r7 := Shift7(127, 1);
  print " ", l7, " ", r7, "\n";
  var ln, rn := ShiftNewtype(255, 8);
  print ln, " ", rn;
  ln, rn := ShiftNewtype(255, 1);
  print " ", ln, " ", rn, "\n";
  var m: M16 := 3;
  print m.Up(16) as int, " ", m.Up(15) as int;
  assert (100 as M7).Shifts() == (0, 72, 50, 0) by {
    assert (100 as M7) << 1 == 72 && (100 as M7) >> 1 == 50;
  }
  var shifts := (100 as M7).Shifts();
  print " ", shifts.0 as int, " ", shifts.1 as int, " ", shifts.2 as int, " ", shifts.3 as int, "\n";
  var s, t := Constants(255, 0xFFFF_FFFF_FFFF_FFFF);
  print s, " ", t, "\n";
  var x, y := LiteralOperand(8);
  print x, " ", y, " ", Shifted, " ", ShiftedLess, "\n";
}
