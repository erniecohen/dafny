// RUN: %exits-with 1 %baredafny verify --cores 1 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%t.missing-worker" "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s.expect"

method Check(x: int)
  requires x > 1
{
  assert x > 0;
}
