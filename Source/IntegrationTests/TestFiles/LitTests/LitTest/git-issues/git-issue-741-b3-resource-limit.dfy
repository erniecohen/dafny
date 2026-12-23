// RUN: %exits-with 4 %verify --cores 1 --standard-libraries:false --solver-path "%review-z3" --resource-limit 1000 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 1 --standard-libraries:false --solver-path "%review-z3" --resource-limit 1000 --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.b3.expect" "%t"

// A resource limit that runs out before the check: Z3 answers a command of the session's setup with an error that
// names the exhausted limit. Both backends report the proof out of resource, not a solver failure.

method T(x: int) {
  assert x * x * x * x - 2 * x * x * x + x * x >= 0;
}
