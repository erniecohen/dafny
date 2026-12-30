// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes=true --error-limit:0 "%s" > "%t"
// RUN: %verify --type-system-refresh --general-newtypes=true --legacy-unchecked-newtype-multiplicity "%S/Inputs/github-issue-871-legacy.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes=true --legacy-unchecked-newtype-multiplicity "%S/Inputs/github-issue-871-control.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/871): the multiplicity m[x] was not checked against the newtype
// it is used as if the type of m was itself a newtype. That proved false.

newtype u8 = x: int | 0 <= x < 256
newtype Bag = m: multiset<int> | true
newtype AnotherBag = b: Bag | b[4] < 256
newtype SmallBag = b: Bag | |b| < 256
type Five = b: Bag | b[3] == 5 witness (multiset{})[3 := 5]

lemma InRange(u: u8)
  ensures u as int < 256
{
}

lemma Variable()
  ensures false
{
  var m: Bag := (multiset{})[3 := 300];
  assert m[3] == 300;
  var u: u8 := m[3]; // error
  InRange(u);
}

lemma Argument(m: Bag)
{
  InRange(m[3]); // error
}

lemma NewtypeOfNewtype(m: AnotherBag)
{
  InRange(m[3]); // error
}

function Result(m: Bag): u8 {
  m[3] // error
}

function Sum(m: Bag, u: u8): u8
  requires u < 10
{
  m[3] + u // error
}

// The controls are accepted

lemma Bounded(m: Bag, f: Five)
  requires m[3] < 256
{
  var u: u8 := m[3];
  assert u as int == m[3];
  InRange(m[3]);
  InRange(f[3]);
}

// A multiplicity is at most the cardinality
lemma FromCardinality(b: SmallBag, m: AnotherBag)
{
  InRange(b[3]);
  InRange(m[4]);
}

lemma Unused(m: Bag, u: u8)
  requires m[3] == u || u < m[3]
{
  var n: nat := m[3];
  var i := m[4];
  assert i >= 0;
}

// A constraint that comes before the declaration of the newtype that it uses
newtype Early = b: Late | b[3] == 5 witness (multiset{})[3 := 5]
newtype Late = m: multiset<int> | true

lemma FromConstraint(e: Early)
{
  InRange(e[3]);
  InRange(e[4]); // error
}
