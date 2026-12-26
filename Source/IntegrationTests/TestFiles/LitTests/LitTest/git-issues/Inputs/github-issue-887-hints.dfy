// See ../github-issue-887.dfy. The hints and warnings show that the quantifiers were split and got triggers.

predicate P(i: int)
predicate Q(i: int)

iterator Split() yields (x: int)
  requires forall i :: P(i)
  requires forall i :: Q(i)
{
  assert forall i :: i >= 0 ==> P(i) && (Q(i) ==> P(i + 1)); // split into two parts
}

iterator NoTrigger() yields (x: int)
{
  assert forall i: int :: i + 0 == i; // warning: no trigger
}
