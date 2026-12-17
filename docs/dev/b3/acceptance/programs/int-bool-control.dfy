// Inside the P3 fragment: int and bool only. The control that every backend must lower.
method AbsTrue(x: int) returns (r: int)
  ensures r >= 0
{
  if x < 0 { r := -x; } else { r := x; }
}

method AbsFalse(x: int) returns (r: int)
  ensures r > 0
{
  if x < 0 { r := -x; } else { r := x; }
}

method AssertFalse(b: bool) {
  assert b || !b;
  assert b;
}

// A loop, outside the P3 fragment; lowered as Boogie cuts it since P6 (issue 123).
method LoopTrue(n: nat) returns (s: int)
  ensures s == n
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && s == i
  {
    s := s + 1;
    i := i + 1;
  }
}

method LoopFalse(n: nat) returns (s: int)
  ensures s == n + 1
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n && s == i
  {
    s := s + 1;
    i := i + 1;
  }
}
