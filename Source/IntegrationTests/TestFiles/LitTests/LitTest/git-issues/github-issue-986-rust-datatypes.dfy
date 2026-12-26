// RUN: %testDafnyForEachCompiler "%s" -- --enforce-determinism --type-system-refresh=true --general-traits=datatype
// RUN: %run --no-verify --target:rs --enforce-determinism --type-system-refresh=true --general-traits=datatype "%s" > "%t"
// RUN: %diff "%s.rust.expect" "%t"
// RUN: %run --no-verify --target:rs --enforce-determinism --type-system-refresh=true --general-traits=datatype --raw-pointers "%s" > "%t"
// RUN: %diff "%s.rust.expect" "%t"

// The Rust compiler accepts this part of github-issue-986-traits.dfy.

trait T { function V(): int }
datatype D extends T = D(x: int) | E { function V(): int { if D? then x else 0 } }
datatype D2 extends T = D2(y: int) { function V(): int { y } }
type SD = d: D | d.D? && d.x > 0 witness D(1)
type SSD = d: SD | d.x < 10 witness D(1)
type ST = t: T | t.V() > 0 witness *
method Main() {
  var a: T, b: T, c: T, e: T, f: T := D(-3), D(5), D(20), E, D2(5);
  assert !(a is SD) && b is SD && c is SD && !(e is SD) && !(f is SD);
  print a is SD, " ", b is SD, " ", c is SD, " ", e is SD, " ", f is SD, "\n"; // false true true false false
  assert !(a is SSD) && b is SSD && !(c is SSD) && !(e is SSD) && !(f is SSD);
  print a is SSD, " ", b is SSD, " ", c is SSD, " ", e is SSD, " ", f is SSD, "\n"; // false true false false false
  assert (a as D).V() == -3 && (b as D).V() == 5;
  assert !(a is ST) && b is ST;
  print a is ST, " ", b is ST, "\n"; // false true
}
