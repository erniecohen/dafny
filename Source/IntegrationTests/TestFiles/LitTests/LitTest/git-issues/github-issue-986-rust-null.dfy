// RUN: %testDafnyForEachCompiler "%s" -- --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy
// RUN: %run --no-verify --target:rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" > "%t"
// RUN: %diff "%s.rust.expect" "%t"
// RUN: %run --no-verify --target:rs --enforce-determinism --type-system-refresh=false --general-newtypes=false --general-traits=legacy --raw-pointers "%s" > "%t"
// RUN: %diff "%s.rust.expect" "%t"

// Type tests and casts of values that may be null. They have to work with both representations of references in Rust.

trait T { function F(): int }
class C extends T {
  const x: int
  constructor(x: int) ensures this.x == x { this.x := x; }
  function F(): int { x }
}
class D extends T {
  constructor() { }
  function F(): int { 1 }
}
type SC = c: C | c.x > 0 witness *
function Fun(t: T?): T? { t } by method { print "once "; return t; }

method Main() {
  var c: T? := new C(5);
  var d: T? := new D();
  var z: T? := new C(0);
  var n: T?, m: C? := null, null;
  assert c is C && !(d is C) && !(n is C) && !(m is C);
  print c is C, " ", d is C, " ", n is C, " ", m is C, "\n"; // true false false false
  assert c is C? && !(d is C?) && n is C?;
  print c is C?, " ", d is C?, " ", n is C?, "\n"; // true false true
  assert c is SC && !(d is SC) && !(z is SC) && !(n is SC) && !(m is SC);
  print c is SC, " ", d is SC, " ", z is SC, " ", n is SC, " ", m is SC, "\n"; // true false false false false
  assert Fun(c) is SC && !(Fun(z) is SC) && Fun(n) is C?;
  var b0, b1, b2 := Fun(c) is SC, Fun(z) is SC, Fun(n) is C?;
  print b0, " ", b1, " ", b2, "\n"; // once once once true false true
}
