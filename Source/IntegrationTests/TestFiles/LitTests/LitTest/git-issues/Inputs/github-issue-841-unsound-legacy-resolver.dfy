// Verified by github-issue-841-legacy.dfy. Every method here proves false.

method ForallBody(x: int)
  requires x <= 0
{
  forall i | 0 <= i < 1 && x > 0
    ensures true
  {
    assert L: x > 0;
  }
  reveal L;
  assert false;
}

method Break(x: int)
  requires x <= 0
{
  label B: {
    if x <= 0 { break B; }
    assert L: x > 0;
  }
  reveal L;
  assert false;
}
