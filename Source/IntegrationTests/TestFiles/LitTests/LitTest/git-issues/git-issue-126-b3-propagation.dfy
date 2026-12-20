// RUN: %verify --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %run --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.run.expect" "%t"
// RUN: %exits-with 1 %build --standard-libraries:false --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --bprint "%t.bpl" "%s" > "%t"
// RUN: %diff "%s.unsupported.expect" "%t"

method Inc(x: int) returns (y: int)
  ensures y == x + 1
{
  y := x + 1;
}

method Main() {
  var y := Inc(41);
  print y, "\n";
}
