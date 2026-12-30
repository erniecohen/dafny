// RUN: %exits-with 4 %verify --cores 1 --relax-definite-assignment --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 1 --relax-definite-assignment --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method ImplicitThen(c: bool) returns (z: int, w: int)
  ensures z == w
{
  z := 0;
  w := 0;
  if c {
    z := 18;
  }
}

method ImplicitElse(c: bool) returns (z: int)
  ensures z == 0
{
  if c {
    z := 0;
  } else {
    z := 1;
  }
}

method EndOfBody() returns (z: int)
  ensures z == 0
{
  z := 1;
}

method MultipleReturns(c: bool, d: bool) returns (z: int)
  ensures z == 0
{
  if c {
    return 0;
  }
  if d {
    return 2;
  }
  return 0;
}

method ReturnInLoop(c: bool) returns (z: int)
  ensures z == 0
{
  while c {
    return 1;
  }
  z := 0;
}

method AfterBreak(c: bool) returns (z: int)
  ensures z == 0
{
  z := 0;
  while c {
    z := 1;
    break;
  }
}

method AfterGoto(c: bool) returns (z: int)
  ensures z == 0
{
  label Done: {
    z := 1;
    if c {
      break Done;
    }
    z := 0;
  }
  return;
}

method OneImplicitPath(c: bool) returns (z: int)
  ensures z == 0
{
  if c {
    return 0;
  } else {
    z := 1;
  }
}
