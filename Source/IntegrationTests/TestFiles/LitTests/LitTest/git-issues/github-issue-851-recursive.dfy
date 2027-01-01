// RUN: %verify --recursive-modules --type-system-refresh --member-invariants --unicode-char=false --allow-deprecation "%s" > "%t"
// RUN: %run --no-verify --target cpp --recursive-modules --type-system-refresh --member-invariants --unicode-char=false --allow-deprecation "%s" >> "%t"
// RUN: %run --no-verify --target cs --recursive-modules --type-system-refresh --member-invariants --unicode-char=false --allow-deprecation "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// With --recursive-modules, the C++ backend printed 8-bit fields of datatypes as characters.

module M {
  newtype u8 = x: int | 0 <= x < 256
  newtype i8 = x: int | -128 <= x < 128
  datatype D = D(x: u8, y: i8, b: bool, s: seq<u8>) | E
  method Main() {
    print D(65, -1, true, [65, 66]), " ", E, "\n";
  }
}
