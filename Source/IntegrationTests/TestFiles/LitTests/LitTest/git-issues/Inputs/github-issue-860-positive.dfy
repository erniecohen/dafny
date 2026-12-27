// Each of these was reported as an error, although no trigger is written

function Sum(s: seq<int>): int {
  if s == [] then 0 else Sum(s[..|s| - 1]) + s[|s| - 1]
}

lemma Induction(a: seq<int>)
  requires Sum(a) > 0
  ensures a[..] != []
{}

method Quantifier(q: seq<int>)
  requires forall a: seq<int> {:nowarn} :: a[..] != q
{}

method Parentheses(q: seq<int>)
  requires forall a: seq<int> {:nowarn} :: ((a))[..] != q
{}

method NestedSlice(q: seq<int>)
  requires forall a: seq<int> {:nowarn} :: a[..][..] != q
{}
