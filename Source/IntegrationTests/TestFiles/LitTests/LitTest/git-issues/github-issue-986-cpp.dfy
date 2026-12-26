// RUN: %exits-with 3 %run --no-verify --unicode-char:false --use-basename-for-filename --show-snippets:false --target cpp "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The C++ compiler does not support type tests against subset types, so it has to reject the program.

newtype int32 = x | -0x8000_0000 <= x < 0x8000_0000
class C {
  const x: int32
  constructor(x: int32) ensures this.x == x { this.x := x; }
}
type SC = c: C | c.x > 0 witness *

method Main() {
  var c := new C(0);
  print c is SC, "\n";
}
