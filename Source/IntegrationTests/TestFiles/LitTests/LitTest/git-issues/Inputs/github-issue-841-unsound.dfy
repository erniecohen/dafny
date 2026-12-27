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

method Expression(x: int)
  requires x <= 0
{
  var y := if x > 0 then assert L: x > 0; 1 else 0;
  reveal L;
  assert false;
}

function F(x: int): int
  requires x > 0
{
  assert Other: x > 0; 1
}

method OtherDeclaration(x: int)
  requires x <= 0
{
  reveal Other;
  assert false;
}
