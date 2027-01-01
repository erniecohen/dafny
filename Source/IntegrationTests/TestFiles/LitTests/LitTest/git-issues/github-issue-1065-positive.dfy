// RUN: %verify --standard-libraries:true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Facts about Std.Ordinal that hold after the repair of
// https://github.com/erniecohen/dafny/issues/1065, with the sums and products at 0 that the
// library stated wrongly.  github-issue-1065.dfy has the facts that must not be provable.

import opened Std.Ordinal

lemma PlusZero(o: ORDINAL)
  ensures Plus(o, 0) == o
{}

lemma PlusOne(o: ORDINAL)
  ensures Plus(o, 1) == o + 1
{}

lemma PlusAgreesWithTheOperatorAtZero(o: ORDINAL)
  ensures Plus(o, 0) == o + 0
{
  PlusDefinition(o, 0);
}

lemma EqualArguments(o: ORDINAL, right: ORDINAL)
  ensures Times(o, right) <= Times(o, right)
{
  TimesIncreasingOnLeft(o, o, right);
}

lemma OneIsBelowTwo(right: ORDINAL)
  ensures right <= Times(2, right)
{
  TimesLeftIdentity(right);
  TimesIncreasingOnLeft(1, 2, right);
}

lemma SuccessorKeepsTheOrder(a: ORDINAL, b: ORDINAL)
  requires a < b
  ensures a + 1 < b + 1
{
  SuccStrictlyIncreasing(a, b);
}
