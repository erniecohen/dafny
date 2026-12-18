// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --arithmetic-solver:2 --disable-nonlinear-arithmetic --resource-limit:1000000 --verification-time-limit:30 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --arithmetic-solver:2 --disable-nonlinear-arithmetic --resource-limit:1000000 --verification-time-limit:30 --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 1 %verify --verification-backend b3 --boogie /noVerify "%s" > "%t"
// RUN: %diff "%s.unsupported.expect" "%t"

method Valid(x: int)
  requires x > 1
{
  assert x > 0;
}

method Invalid(x: int)
{
  assert x > 0;
}
