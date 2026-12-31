// NONUNIFORM: Rust-specific regression, compared with C#.
// RUN: %baredafny run --target=cs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --enforce-determinism --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The default value of a tuple ignored the witnesses of the subset types of its components.

type Odd = x: int | x % 2 == 1 witness 7
type OddThird = x: Odd | x % 3 == 1 witness 13
type OddByte = x: bv8 | x & 1 == 1 witness 3
type Third = x: int | x % 3 == 0 witness 0
type NonEmpty = s: seq<int> | |s| > 0 witness [4]
type Let = x: int | x > 2 witness (var q := 3; q)
newtype Five = x: int | true witness 5 { const k := 1 }
type Seventh = x: Five | x % 7 == 0

const direct: Odd
const pair: (Seventh, Odd)
const nested: ((Odd, OddThird), (bool, (OddByte, Third)))
const collections: (seq<Odd>, NonEmpty)
const withLet: (Let, int)
const withGhost: (ghost int, Odd, bool)

datatype D = D(x: int) { const q: (Odd, Odd) }
newtype N = x: int | true { const q: (int, Odd) }

// Type arguments for which the default of the base type is a value are accepted.
datatype G<T(0)> = G(x: int) {
  const c: T
  const e: (T, int)
  static const s: T
}
method M<T(0)>() returns (r: T) { r := G<T>.G(0).c; }
function F<T(0)>(x: int): T { G<T>.G(x).c }
method NoDefault<T>(x: T) returns (r: T) { r := x; }

method Main() {
  assert direct % 2 == 1 && pair.0 % 7 == 0 && pair.1 % 2 == 1 && nested.0.1 % 3 == 1;
  print direct, " ", pair, " ", nested, " ", collections, " ", withLet, " ", withGhost.1, " ", withGhost.2, "\n";
  print D(1).q, " ", (3 as N).q, "\n";
  var g: G<Third> := G(1);
  print g.c, " ", g.e, " ", G<Third>.s, "\n";
  var gs: G<seq<Odd>> := G(1);
  print gs.c, " ", gs.e, "\n";
  var gt: G<(int, Third)> := G(1);
  print gt.c, " ", gt.e, "\n";
  var m := M<Third>();
  var o := NoDefault<Odd>(9);
  print m, " ", F<int>(0), " ", o, "\n";
}
