// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes=true --error-limit:0 "%s" > "%t"
// RUN: %run --type-system-refresh --general-newtypes=true --target:py "%S/Inputs/github-issue-854-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/854): the multiplicity m[x] of a multiset, used as a value of an
// integer newtype, crashed the resolver. Every such use must be checked against the constraint of the newtype.

newtype u8 = x: int | 0 <= x < 256
newtype Natural = x: int | 0 <= x
newtype Large = x: int | x == 0 || 10 <= x witness 10

method Assign(m: multiset<int>)
  requires m[3] < 256
{
  var u: u8 := m[3];
  assert u as int == m[3];
  var n: Natural := m[4];
  assert n >= 0;
  var i: int := m[4];
  assert i >= 0;
  assert false; // error
}

method Unchecked(m: multiset<int>) {
  var u: u8 := m[3]; // error: may be 256 or more
}

method UncheckedUpdate(m: multiset<int>) {
  var n := m[3 := 300];
  var u: u8 := n[3]; // error: is 300
}

method UncheckedLarge(m: multiset<int>)
  requires m[3] == 5
{
  var u: Large := m[3]; // error: 5 is not in the type
}

function Result(m: multiset<int>): u8 {
  m[3] // error: may be 256 or more
}

function Checked(m: multiset<int>, v: u8): u8
  requires m[3] < 100 && v < 100
{
  m[3] + v
}

// These uses never crashed, and need no bound for m[3]
method Compare(m: multiset<int>, u: u8)
  requires m[3] == u || u < m[3]
{
  var k := m[3 := u];
  assert k[3] == u;
}

method Join(m: multiset<int>, u: u8, b: bool) {
  var c := if b then u else m[3];
  assert b ==> c == u;
  assert !b ==> c == m[3];
  assert c as int < 256; // error: c can be m[3]
}

method UncheckedUses(m: multiset<int>, u: u8, b: bool, a: array<u8>)
  requires a.Length == 1
  modifies a
{
  if
  case true => var c: u8 := if b then u else m[3]; // error
  case true => var c := Checked(multiset{}, m[3]); // error (twice: the precondition also fails)
  case true => a[0] := m[3]; // error
  case true => var f: () -> u8 := () => m[3]; // error
  case true => var s: seq<u8> := [m[3]]; // error
  case true => var s: seq<u8> := [u][0 := m[3]]; // error
  case true => var x := u; x := m[3]; var y: u8 := x; // error
  case true => var x := m[3] + u; // error
}
