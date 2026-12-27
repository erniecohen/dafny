// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype U8 = x: int | 0 <= x < 256

function BadDisplay(counts: multiset<int>): seq<U8>
  requires counts[1] == 256
{
  [counts[1], 7]
}

function BadSequence(counts: multiset<int>): seq<U8>
  requires counts[1] == 256
{
  seq(3, i => counts[1])
}

function BadLambda(counts: multiset<int>): int -> U8
  requires counts[1] == 256
{
  i => counts[1]
}

method StillConsistent(counts: multiset<int>)
  requires counts[1] == 2
{
  var q: seq<U8> := [counts[1], 7];
  assert q[0] == 2;
  assert false;
}

method BadArrayInitializer(counts: multiset<int>)
  requires counts[1] == 256
{
  var a := new U8[1](i => counts[1]);
}

method BadArrayDisplay(counts: multiset<int>)
  requires counts[1] == 256
{
  var a := new U8[] [counts[1]];
}
