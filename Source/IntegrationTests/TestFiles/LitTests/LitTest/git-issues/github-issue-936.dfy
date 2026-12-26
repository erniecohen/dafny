// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The result of an operation of a bit-vector newtype is reduced to the width of the bit-vector. In Rust, bv7 is a u8.

newtype B1 = bv1
newtype B7 = bv7
newtype B9 = x: bv9 | true
newtype B33 = bv33
newtype B65 = bv65
newtype B127 = bv127
type Small = x: B7 | x < 100

// A newtype with members is a struct in Rust
newtype M7 = bv7 {
  predicate IsMax() { this == 127 }
  function Next(): M7 { this + 1 }
}
newtype M8 = bv8 {
  const max: M8 := 255
}

// Control: the type is the bit-vector itself
method Plain(a: bv7, b: bv7) returns (r: seq<bv7>)
  requires a == 100 && b == 60
  ensures r == [32, 40, 112, 28, 27, 72]
{
  assert a + b == 32 && a - b == 40 && a * b == 112 && -a == 28 && !a == 27 && a << 1 == 72;
  r := [a + b, a - b, a * b, -a, !a, a << 1];
}

method Newtype(a: B7, b: B7) returns (r: seq<B7>)
  requires a == 100 && b == 60
  ensures r == [32, 40, 27, 32, 112]
{
  assert a + b == 32 && a - b == 40 && !a == 27 && b << 3 == 96;
  assert a + b + b - b == 32;
  var two: B7 := 2;
  assert b * two == 120 && two * (b - 4) == 112;
  r := [a + b, a - b, !a, a + b + b - b, two * (b - 4)];
}

method Subset(a: Small, b: Small) returns (r: seq<B7>)
  requires a == 90 && b == 70
  ensures r == [32, 37]
{
  assert a + b == 32 && !a == 37;
  r := [a + b, !a];
}

method Widths(a: B1, b: B9, c: B33, d: B65, e: B127)
  returns (r: B1, s: B9, t: B33, u: B65, v: B127)
  requires a == 1 && b == 0x1FF && c == 0x1_FFFF_FFFF && d == 0x1_FFFF_FFFF_FFFF_FFFF
  requires e == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF
  ensures r == 0 && s == 1 && t == 2 && u == 3 && v == 4
{
  r := a + 1;
  s := b + 2;
  t := c + 3;
  u := d + 4;
  v := e + 5;
}

method Members(a: M7, b: M7, c: M8, d: M8)
  returns (r: seq<M7>, s: seq<M8>)
  requires a == 100 && b == 60 && c == 12 && d == 10
  ensures r == [32, 40, 27, 36, 124, 88, 1, 40]
  ensures s == [22, 2, 120, 1, 2, 8, 14, 6, 243]
{
  assert a + b == 32 && a - b == 40 && !a == 27 && a & b == 36 && a | b == 124 && a ^ b == 88;
  assert a / b == 1 && a % b == 40;
  r := [a + b, a - b, !a, a & b, a | b, a ^ b, a / b, a % b];
  assert c + d == 22 && c * d == 120 && c / d == 1 && c % d == 2 && c & d == 8 && c | d == 14 && c ^ d == 6 && !c == 243;
  s := [c + d, c - d, c * d, c / d, c % d, c & d, c | d, c ^ d, !c];
}

method Main() {
  var p := Plain(100, 60);
  print p, "\n";
  var n := Newtype(100, 60);
  print n, "\n";
  var m := Subset(90, 70);
  print m, "\n";
  var r, s, t, u, v := Widths(1, 0x1FF, 0x1_FFFF_FFFF, 0x1_FFFF_FFFF_FFFF_FFFF, 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF);
  print [r as int, s as int, t as int, u as int, v as int], "\n";
  var x, y := Members(100, 60, 12, 10);
  for i := 0 to |x| {
    print x[i] as int, " ";
  }
  print "\n";
  for i := 0 to |y| {
    print y[i] as int, " ";
  }
  print "\n";
  var max: M7 := 126;
  max := max.Next();
  print max.IsMax(), " ", max.Next() as int, " ", (12 as M8).max as int, "\n";
}
