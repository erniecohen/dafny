// RUN: %exits-with 4 %verify --standard-libraries:true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Two statements of Std.Ordinal were false, and each proved false
// (https://github.com/erniecohen/dafny/issues/1065): the function Plus gave Plus(o, 0) == 0,
// against the {:axiom} lemma PlusDefinition, and the {:axiom} lemma TimesIncreasingOnLeft
// concluded a strict inequality.  Every lemma here must have its error.

import opened Std.Ordinal

lemma PlusDefinitionAtZero()
  ensures false // error
{
  PlusDefinition(1, 0);
}

lemma PlusDefinitionEverywhere()
  ensures false // error
{
  forall left: ORDINAL, right: ORDINAL {
    PlusDefinition(left, right);
  }
  assert Plus(1, 0) == 1 + 0;
}

lemma TimesIncreasingOnLeftAtEqualArguments()
  ensures false // error
{
  TimesIncreasingOnLeft(1, 1, 1);
}

lemma TimesIncreasingOnLeftAtZero()
  ensures false // error
{
  // Both products are 0, although 1 < 2.
  TimesIncreasingOnLeft(1, 2, 0);
}

lemma NotStrictAtALimit()
{
  // Both products are the first infinite ordinal, although 1 < 2.
  TimesIncreasingOnLeft(1, 2, Omega());
  assert Times(1, Omega()) < Times(2, Omega()); // error
}
