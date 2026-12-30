// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes "%S/Inputs/github-issue-858-newtype.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/858): the slices of arrays with bit-vector bounds in
// functions crashed the verifier.

function Drop(a: array<int>, b: bv8): seq<int>
  requires b as int <= a.Length
  reads a
{
  a[b..]
}

function Take(a: array<int>, b: bv8): seq<int>
  requires b as int <= a.Length
  reads a
{
  a[..b]
}

function Both(a: array<int>, b: bv8, c: bv16): seq<int>
  requires b as int <= c as int <= a.Length
  reads a
{
  a[b..c]
}

function Mixed(a: array<int>, b: bv8, i: int): seq<int>
  requires b as int <= i <= a.Length
  reads a
{
  a[b..i]
}

method Use(a: array<int>)
  requires a.Length == 4
{
  assert Drop(a, 1) == a[1..];
  assert Take(a, 3) == a[..3];
  assert Both(a, 1, 3) == a[1..3];
  assert Mixed(a, 1, 3) == a[1..3];
  assert |Both(a, 1, 3)| == 3; // error: it is 2
}

function OutOfRange(a: array<int>, b: bv8): seq<int>
  reads a
{
  a[b..] // error: lower bound
}

function OutOfOrder(a: array<int>, b: bv8, c: bv8): seq<int>
  requires b as int <= a.Length
  requires c as int <= a.Length
  reads a
{
  a[b..c] // error: range
}

function NotReadable(a: array<int>, b: bv8): seq<int>
  requires b as int < a.Length
{
  a[b..] // error: insufficient reads clause
}

// An empty slice reads nothing
function Empty(a: array<int>, b: bv8): seq<int>
  requires b as int <= a.Length
{
  a[b..b]
}
