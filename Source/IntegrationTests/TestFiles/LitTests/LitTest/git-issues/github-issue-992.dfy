// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/992): the Java code for a class that extends a generic trait at a type
// with a primitive representation, such as G<u16>, did not compile, because its members did not have the types that the trait
// declares: "short Get()" instead of "java.lang.Short Get()".

newtype u8 = x: int | 0 <= x < 0x100
newtype u16 = x: int | 0 <= x < 0x1_0000
newtype i32 = x: int | -0x8000_0000 <= x < 0x8000_0000
newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
newtype Letter = c: char | true

trait G<X(==)> extends object {
  function Get(): X
  function Id(x: X, n: nat): (y: X) ensures y == x decreases n
  method Put(x: X) returns (y: X) ensures y == x decreases 0
  method Two(x: X, ghost g: int) returns (y: X, ghost h: int, z: X) ensures y == x && z == Get() decreases 0
  method Gen<Y>(x: X, y: Y) returns (r: X) ensures r == x decreases 0
  function Both(b: bool): X { if b then Get() else Id(Get(), 0) }
  method Default(x: X) returns (y: X) ensures y == x decreases 0 { y := Id(x, 1); }
}

// An intermediate trait that repeats a declaration
trait H<Z(==)> extends G<Z> {
  function Get(): Z
  function More(z: Z): (y: Z) ensures y == z
}

method Use<X(==)>(g: G<X>, x: X) {
  var a := g.Put(x);
  var b, _, c := g.Two(x, 0);
  var d := g.Gen(x, true);
  var e := g.Default(x);
  assert a == b == d == e == x && c == g.Get();
  print a == x, b == x, c == g.Get(), d == x, e == x, g.Id(x, 2) == x, g.Both(true) == g.Get(), "\n";
}

// A trait with fields
trait Fields<X> extends object {
  var f: X
  const k: X
  method Set(x: X) modifies this ensures f == x { f := x; }
}

class Bitvectors extends Fields<bv16> {
  constructor (x: bv16) ensures f == k == x { f, k := x, x; }
}

class Characters extends Fields<char> {
  constructor (x: char) ensures f == k == x { f, k := x, x; new; if f == 'v' { f := k; } }
}

// A datatype that extends a generic trait
trait Base<X> {
  function Value(): X
  function Same(x: X): X { x }
  method Out() returns (x: X) ensures x == Value() { x := Value(); }
}

datatype Data extends Base<u16> = Data(a: u16, b: int) {
  function Value(): u16 { a }
}

// Types that contain the type parameter
trait Compound<X> extends object {
  function Array(x: array<X>): array<X>
  function Apply(f: X -> X, x: X): X
  method Slice(x: array<X>) returns (y: array<X>, z: seq<X>) ensures y == x && z == x[..]
}

class CompoundBytes extends Compound<u8> {
  constructor () {}
  function Array(x: array<u8>): array<u8> { x }
  function Apply(f: u8 -> u8, x: u8): u8 { f(x) }
  method Slice(x: array<u8>) returns (y: array<u8>, z: seq<u8>) ensures y == x && z == x[..] { y, z := x, x[..]; }
}

class U8Class extends H<u8> {
  constructor () {}
  function Get(): u8 { 200 }
  function Id(x: u8, n: nat): (y: u8) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: u8) returns (y: u8) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: u8, ghost g: int) returns (y: u8, ghost h: int, z: u8) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: u8, y: Y) returns (r: u8) ensures r == x decreases 0 { r := x; }
  function More(z: u8): (y: u8) ensures y == z { z }
}

class U16Class extends H<u16> {
  constructor () {}
  function Get(): u16 { 50000 }
  function Id(x: u16, n: nat): (y: u16) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: u16) returns (y: u16) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: u16, ghost g: int) returns (y: u16, ghost h: int, z: u16) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: u16, y: Y) returns (r: u16) ensures r == x decreases 0 { r := x; }
  function More(z: u16): (y: u16) ensures y == z { z }
}

class I32Class extends H<i32> {
  constructor () {}
  function Get(): i32 { -2000000000 }
  function Id(x: i32, n: nat): (y: i32) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: i32) returns (y: i32) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: i32, ghost g: int) returns (y: i32, ghost h: int, z: i32) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: i32, y: Y) returns (r: i32) ensures r == x decreases 0 { r := x; }
  function More(z: i32): (y: i32) ensures y == z { z }
}

class U64Class extends H<u64> {
  constructor () {}
  function Get(): u64 { 0xFFFF_FFFF_FFFF_FFF0 }
  function Id(x: u64, n: nat): (y: u64) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: u64) returns (y: u64) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: u64, ghost g: int) returns (y: u64, ghost h: int, z: u64) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: u64, y: Y) returns (r: u64) ensures r == x decreases 0 { r := x; }
  function More(z: u64): (y: u64) ensures y == z { z }
}

class BV8Class extends H<bv8> {
  constructor () {}
  function Get(): bv8 { 200 }
  function Id(x: bv8, n: nat): (y: bv8) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: bv8) returns (y: bv8) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: bv8, ghost g: int) returns (y: bv8, ghost h: int, z: bv8) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: bv8, y: Y) returns (r: bv8) ensures r == x decreases 0 { r := x; }
  function More(z: bv8): (y: bv8) ensures y == z { z }
}

class BV32Class extends H<bv32> {
  constructor () {}
  function Get(): bv32 { 3000000000 }
  function Id(x: bv32, n: nat): (y: bv32) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: bv32) returns (y: bv32) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: bv32, ghost g: int) returns (y: bv32, ghost h: int, z: bv32) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: bv32, y: Y) returns (r: bv32) ensures r == x decreases 0 { r := x; }
  function More(z: bv32): (y: bv32) ensures y == z { z }
}

class BV64Class extends H<bv64> {
  constructor () {}
  function Get(): bv64 { 0xFFFF_FFFF_FFFF_FFF0 }
  function Id(x: bv64, n: nat): (y: bv64) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: bv64) returns (y: bv64) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: bv64, ghost g: int) returns (y: bv64, ghost h: int, z: bv64) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: bv64, y: Y) returns (r: bv64) ensures r == x decreases 0 { r := x; }
  function More(z: bv64): (y: bv64) ensures y == z { z }
}

class BoolClass extends H<bool> {
  constructor () {}
  function Get(): bool { true }
  function Id(x: bool, n: nat): (y: bool) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: bool) returns (y: bool) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: bool, ghost g: int) returns (y: bool, ghost h: int, z: bool) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: bool, y: Y) returns (r: bool) ensures r == x decreases 0 { r := x; }
  function More(z: bool): (y: bool) ensures y == z { z }
}

class CharClass extends H<char> {
  constructor () {}
  function Get(): char { '\U{1F600}' }
  function Id(x: char, n: nat): (y: char) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: char) returns (y: char) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: char, ghost g: int) returns (y: char, ghost h: int, z: char) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: char, y: Y) returns (r: char) ensures r == x decreases 0 { r := x; }
  function More(z: char): (y: char) ensures y == z { z }
}

class LetterClass extends H<Letter> {
  constructor () {}
  function Get(): Letter { 'b' }
  function Id(x: Letter, n: nat): (y: Letter) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: Letter) returns (y: Letter) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: Letter, ghost g: int) returns (y: Letter, ghost h: int, z: Letter) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: Letter, y: Y) returns (r: Letter) ensures r == x decreases 0 { r := x; }
  function More(z: Letter): (y: Letter) ensures y == z { z }
}

class IntClass extends H<int> {
  constructor () {}
  function Get(): int { -5 }
  function Id(x: int, n: nat): (y: int) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: int) returns (y: int) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: int, ghost g: int) returns (y: int, ghost h: int, z: int) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: int, y: Y) returns (r: int) ensures r == x decreases 0 { r := x; }
  function More(z: int): (y: int) ensures y == z { z }
}

class StringClass extends H<string> {
  constructor () {}
  function Get(): string { "ab" }
  function Id(x: string, n: nat): (y: string) ensures y == x decreases n { if n == 0 then x else Id(x, n - 1) }
  method Put(x: string) returns (y: string) ensures y == x decreases 0 { y := x; if x == Get() { return Id(x, 1); } }
  method Two(x: string, ghost g: int) returns (y: string, ghost h: int, z: string) ensures y == x && z == Get() decreases 0 { y, h, z := x, g, Get(); }
  method Gen<Y>(x: string, y: Y) returns (r: string) ensures r == x decreases 0 { r := x; }
  function More(z: string): (y: string) ensures y == z { z }
}

// Functions as values, where the function declares a character as such or as a type parameter
function Identity<T>(x: T): T { x }

datatype Tagged = Tagged(c: char, i: int) {
  function Get(d: char, i: int): char { if i == 0 then d else c }
}

method TestFunctionValues() {
  var id, get := Identity<char>, Tagged('d', 1).Get;
  print id('a'), get('e', 0), get('e', 1), "\n";
}

method TestU8() {
  var cU8 := new U8Class();
  Use<u8>(cU8, 200); Use<u8>(cU8, 100);
  print cU8.Get(), " ", cU8.Id(100, 1), " ", cU8.More(100) == 100, cU8.Get() == (cU8 as G<u8>).Get(), "\n";
}

method TestU16() {
  var cU16 := new U16Class();
  Use<u16>(cU16, 50000); Use<u16>(cU16, 40000);
  print cU16.Get(), " ", cU16.Id(40000, 1), " ", cU16.More(40000) == 40000, cU16.Get() == (cU16 as G<u16>).Get(), "\n";
}

method TestI32() {
  var cI32 := new I32Class();
  Use<i32>(cI32, -2000000000); Use<i32>(cI32, 1000000);
  print cI32.Get(), " ", cI32.Id(1000000, 1), " ", cI32.More(1000000) == 1000000, cI32.Get() == (cI32 as G<i32>).Get(), "\n";
}

method TestU64() {
  var cU64 := new U64Class();
  Use<u64>(cU64, 0xFFFF_FFFF_FFFF_FFF0); Use<u64>(cU64, 0x8000_0000_0000_0000);
  print cU64.Get(), " ", cU64.Id(0x8000_0000_0000_0000, 1), " ", cU64.More(0x8000_0000_0000_0000) == 0x8000_0000_0000_0000, cU64.Get() == (cU64 as G<u64>).Get(), "\n";
}

method TestBv8() {
  var cBv8 := new BV8Class();
  Use<bv8>(cBv8, 200); Use<bv8>(cBv8, 100);
  print cBv8.Get(), " ", cBv8.Id(100, 1), " ", cBv8.More(100) == 100, cBv8.Get() == (cBv8 as G<bv8>).Get(), "\n";
}

method TestBv32() {
  var cBv32 := new BV32Class();
  Use<bv32>(cBv32, 3000000000); Use<bv32>(cBv32, 7);
  print cBv32.Get(), " ", cBv32.Id(7, 1), " ", cBv32.More(7) == 7, cBv32.Get() == (cBv32 as G<bv32>).Get(), "\n";
}

method TestBv64() {
  var cBv64 := new BV64Class();
  Use<bv64>(cBv64, 0xFFFF_FFFF_FFFF_FFF0); Use<bv64>(cBv64, 7);
  print cBv64.Get(), " ", cBv64.Id(7, 1), " ", cBv64.More(7) == 7, cBv64.Get() == (cBv64 as G<bv64>).Get(), "\n";
}

method TestBool() {
  var cBool := new BoolClass();
  Use<bool>(cBool, true); Use<bool>(cBool, false);
  print cBool.Get(), " ", cBool.Id(false, 1), " ", cBool.More(false) == false, cBool.Get() == (cBool as G<bool>).Get(), "\n";
}

method TestChar() {
  var cChar := new CharClass();
  Use<char>(cChar, '\U{1F600}'); Use<char>(cChar, 'a');
  print cChar.Get(), " ", cChar.Id('a', 1), " ", cChar.More('a') == 'a', cChar.Get() == (cChar as G<char>).Get(), "\n";
}

method TestLetter() {
  var cLetter := new LetterClass();
  Use<Letter>(cLetter, 'b'); Use<Letter>(cLetter, 'a');
  print cLetter.Get(), " ", cLetter.Id('a', 1), " ", cLetter.More('a') == 'a', cLetter.Get() == (cLetter as G<Letter>).Get(), "\n";
}

method TestInt() {
  var cInt := new IntClass();
  Use<int>(cInt, -5); Use<int>(cInt, 6);
  print cInt.Get(), " ", cInt.Id(6, 1), " ", cInt.More(6) == 6, cInt.Get() == (cInt as G<int>).Get(), "\n";
}

method TestString() {
  var cString := new StringClass();
  Use<string>(cString, "ab"); Use<string>(cString, "c");
  print cString.Get(), " ", cString.Id("c", 1), " ", cString.More("c") == "c", cString.Get() == (cString as G<string>).Get(), "\n";
}

method TestOuts() {
  var cU16 := new U16Class();
  var p, _, q := cU16.Two(40000, 0);
  var r := cU16.Put(50000);
  assert p == 40000 && q == r == 50000;
  print p, " ", q, " ", r, " ", p == 40000, q == r, "\n";
}

method TestFields() {
  var bits := new Bitvectors(50000);
  var chars := new Characters('v');
  bits.Set(40000); chars.Set('w');
  var bitFields: Fields<bv16>, charFields: Fields<char> := bits, chars;
  assert bits.f == bitFields.f == 40000 && chars.f == charFields.f == 'w' && bits.k == 50000 && chars.k == 'v';
  print bits.f, " ", bitFields.f, " ", bits.k, " ", chars.f, chars.k, charFields.f, " ", bits.f == bitFields.f, bitFields.k == bitFields.k, "\n";
  charFields.f := 'z';
  print chars.f, chars.f == 'z', "\n";
}

method TestData() {
  var data := Data(50000, 1);
  var out := data.Out();
  print data.Value(), " ", (data as Base<u16>).Value(), " ", data.Same(40000), " ", out == data.Value(), "\n";
}

method TestCompound() {
  var compound := new CompoundBytes();
  var a := new u8[1](_ => 200);
  var y, z := compound.Slice(a);
  assert y == a && z == [200];
  print y == a, z == [200], compound.Array(a) == a, compound.Apply(x => x, 200) == 200, "\n";
}

method Main() {
  TestFunctionValues();
  TestU8();
  TestU16();
  TestI32();
  TestU64();
  TestBv8();
  TestBv32();
  TestBv64();
  TestBool();
  TestChar();
  TestLetter();
  TestInt();
  TestString();
  TestOuts();
  TestFields();
  TestData();
  TestCompound();
}
