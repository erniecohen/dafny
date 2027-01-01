// RUN: %run --target cs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --target rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Conversions of native integers and bitvectors to char

module P1 {
  method RunAll() {
    var b: bv16 := 65; var c := b as char; print c, "\n";
    var d: bv32 := 66; print d as char, "\n";
    var e: bv64 := 67; print e as char, "\n";
    var f: bv8 := 68; print f as char, "\n";
  }
}

module P2 {
  newtype u16x = x: int | 0 <= x < 0x1_0000
  newtype u8x = x: int | 0 <= x < 256
  newtype u32x = x: int | 0 <= x < 0x1_0000_0000
  newtype i64x = x: int | -9 <= x < 0x1_0000_0000_0000
  newtype u128x = x: int | 0 <= x < 0x1_0000_0000_0000_0000_0000
  method Conv(a: bv16, b: bv32, c: bv64, d: bv8, e: bv100, f: bv7) requires a < 100 && b < 100 && c < 100 && d < 100 && e < 100 && f < 100 {
    print a as char, b as char, c as char, d as char, e as char, f as char, "\n";
    var ch := a as char; print ch, [b as char, c as char], "\n";
  }
  method Conv2(a: u16x, b: u32x, c: i64x, d: u8x, e: u128x) requires a < 100 && b < 100 && 0 <= c < 100 && d < 100 && e < 100 {
    print a as char, b as char, c as char, d as char, e as char, "\n";
    var s := [a]; print s[0] as char, "\n";
  }
  method RunAll() { Conv(65, 66, 67, 68, 69, 70); Conv2(71, 72, 73, 74, 75); print 0x1F600 as bv32 as char == '\U{1F600}', "\n"; }
}

method Main() {
  P1.RunAll();
  P2.RunAll();
}
