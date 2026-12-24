// RUN: %verify --cores 1 --standard-libraries:false --solver-path "%review-z3" --verification-time-limit:1 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %verify --cores 1 --standard-libraries:false --solver-path "%review-z3" --verification-time-limit:1 --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method CheckBothPaths(x: int) {
  var y := x;
  if x < 0 {
    y := -x;
  }
  assert y >= 0;
}
