// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Arithmetic on a type synonym, a subset type or a newtype of a bit-vector wraps around, as on the bit-vector. The
// generated Rust code panicked.

type Synonym = bv8
type Subset = x: bv8 | x != 77 witness 0
type Nested = x: Subset | x != 78 witness 0
newtype Newtype = bv8
type SubsetOfNewtype = x: Newtype | x != 77 witness 0
newtype WithMembers = bv32 {
  function Previous(): WithMembers { this - 1 }
}
newtype N7 = bv7
type S32 = bv32
type S64 = x: bv64 | true
newtype N128 = bv128

// Control
method Plain(a: bv8, b: bv8) returns (r: seq<bv8>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestSynonym(a: Synonym, b: Synonym) returns (r: seq<Synonym>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestSubset(a: Subset, b: Subset) returns (r: seq<bv8>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestNested(a: Nested, b: Nested) returns (r: seq<bv8>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestNewtype(a: Newtype, b: Newtype) returns (r: seq<Newtype>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestSubsetOfNewtype(a: SubsetOfNewtype, b: SubsetOfNewtype) returns (r: seq<Newtype>)
  requires a == 200 && b == 100
  ensures r == [44, 156, 32, 56]
{
  r := [a + b, b - a, a * b, -a];
}

method TestWithMembers(a: WithMembers) returns (r: WithMembers, s: WithMembers, t: WithMembers, u: WithMembers)
  requires a == 0xFFFF_FFFF
  ensures r == 1 && s == 2 && t == 1 && u == 1
{
  r := a + 2;
  s := 1 - a;
  t := a * a;
  u := -a;
}

method TestN7(a: N7, b: N7) returns (r: seq<N7>)
  requires a == 100 && b == 60
  ensures r == [32, 88, 112, 28]
{
  r := [a + b, b - a, a * b, -a];
}

method TestWide(a: S32, b: S64, c: N128) returns (r: S32, s: S64, t: N128)
  requires a == 0xFFFF_FFFF && b == 0 && c == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF
  ensures r == 4 && s == 0xFFFF_FFFF_FFFF_FFFF && t == 6
{
  r := a + 5;
  s := b - 1;
  t := c + 7;
}

// A literal as the left operand
method TestLiteral(a: Synonym, b: Newtype) returns (r: Synonym, s: Newtype, t: bv8)
  requires a == 200 && b == 200
  ensures r == 199 && s == 56 && t == 3
{
  r := 255 + a;
  s := 0 - b;
  t := (255 as bv8) + 4;
}

method Main() {
  var r := Plain(200, 100);
  print r, "\n";
  r := TestSynonym(200, 100);
  print r, "\n";
  r := TestSubset(200, 100);
  print r, "\n";
  r := TestNested(200, 100);
  print r, "\n";
  var n := TestNewtype(200, 100);
  print n, "\n";
  n := TestSubsetOfNewtype(200, 100);
  print n, "\n";
  var a, b, c, d := TestWithMembers(0xFFFF_FFFF);
  print [a as int, b as int, c as int, d as int], " ", (0 as WithMembers).Previous() as int, "\n";
  var n7 := TestN7(100, 60);
  print n7, "\n";
  var s, t, u := TestWide(0xFFFF_FFFF, 0, 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF);
  print s, " ", t, " ", u, "\n";
  var v, w, x := TestLiteral(200, 200);
  print v, " ", w, " ", x, "\n";
}
