// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.b3.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --legacy-b3-check-visibility "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// Native Boogie decides which definitions are available once per split, not per assertion: it merges the
// visibility states of all the assertions of a split, and a state that reveals everything except f hides f
// from the whole split. By default a method is one split. The ensures are checked once, after every return.
// B3 fails the same checks as native verification; only the counts in its summary differ. With
// --legacy-b3-check-visibility it uses the state at each check alone and proves the negative controls.

function f(x: int): int { x + 1 }

// Negative controls: B3 fails these as native Boogie does.
method Split(y: int) {
  hide *;
  reveal f;
  assert f(1) == 2; // Error: f is hidden from the whole split.
  reveal *;
  hide f;
  assert y == y;
}

method Return(c: bool) returns (r: int)
  ensures r == 2
{
  hide *;
  reveal f;
  if c {
    r := f(1);
    return; // Error: the ensures are checked after every return path, where f is hidden.
  }
  reveal *;
  hide f;
  r := 2;
}

method LoopReturn(n: nat) returns (r: int)
  ensures r == 2
{
  hide *;
  reveal f;
  var i := 0;
  r := 0;
  while i < n
    invariant 0 <= i <= n
  {
    if i == 3 { r := f(1); return; } // Error
    i := i + 1;
  }
  reveal *;
  hide f;
  r := 2;
}

// Vacuity controls: a false assertion in the same context still fails.
method SplitVacuity(y: int) {
  hide *;
  reveal f;
  assert f(1) == 2; // Error
  assert false; // Error
  reveal *;
  hide f;
  assert y == y;
}

method ReturnVacuity(c: bool) returns (r: int)
  ensures r == 2
{
  hide *;
  reveal f;
  if c {
    r := f(1);
    assert false; // Error
    return;
  }
  reveal *;
  hide f;
  r := 2;
}

// Positive controls: without a later state that reveals by default, f stays available.
method SplitControl(y: int) {
  hide *;
  reveal f;
  assert f(1) == 2;
  assert y == y;
}

// With each assertion, and each return, in a split of its own, the state at the check is what counts.
method {:isolate_assertions} SplitIsolated(y: int) {
  hide *;
  reveal f;
  assert f(1) == 2;
  reveal *;
  hide f;
  assert y == y;
}

method {:isolate_assertions} ReturnIsolated(c: bool) returns (r: int)
  ensures r == 2
{
  hide *;
  reveal f;
  if c {
    r := f(1);
    return;
  }
  reveal *;
  hide f;
  r := 2;
}

method {:isolate_assertions} SplitIsolatedVacuity(y: int) {
  hide *;
  reveal f;
  assert f(1) == 2;
  assert false; // Error
  reveal *;
  hide f;
  assert y == y;
}
