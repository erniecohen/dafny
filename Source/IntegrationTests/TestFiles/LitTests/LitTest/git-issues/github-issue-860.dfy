// RUN: %exits-with 4 %verify --show-hints "%s" > "%t"
// RUN: %exits-with 4 %verify --show-hints --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify "%S/Inputs/github-issue-860-positive.dfy" >> "%t"
// RUN: %exits-with 2 %verify "%S/Inputs/github-issue-860-explicit.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/860): a slice "a[..]" of a sequence variable translates
// into the variable, which is not allowed as a trigger. It was selected as one, and then reported as an error.

function Sum(s: seq<int>): int {
  if s == [] then 0 else Sum(s[..|s| - 1]) + s[|s| - 1]
}

ghost predicate P(s: seq<int>)

// The other terms are still selected
method Selected(q: seq<int>, f: int -> seq<int>)
  requires forall a: seq<int> :: P(a[..]) ==> a[..] != q
  requires forall i: int :: f(i)[..] != q
  requires forall a: seq<int>, i: nat | i < |a| :: a[..i] != q
{
  assert P(q) ==> false;
  assert f(3) != q;
}

lemma NotInductive(a: seq<int>)
  ensures a[..] != [1] // error
{}

method Vacuity(q: seq<int>)
  requires forall a: seq<int> :: P(a[..]) ==> a[..] != q
{
  assert false; // error
}
