// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// The `by method` body that a refining module gives to a function together with its body is verified.

abstract module A {
  function F(): int
  predicate P(x: int)
  function Post(x: int): (r: int) ensures r >= 0
  ghost function G(): int
}

module Wrong refines A {
  function F(): int { 2 } by method { return 3; }  // error
  predicate P(x: int) { x > 0 } by method { return true; }  // error
  function Post ... { if x < 0 then -x else x } by method { r := x; }  // error
  function G(): int { 2 } by method { return 3; }  // error
}

module Loops refines A {
  function F(): int { 2 } by method {
    while true { }  // error: the loop does not terminate
  }
}

module Right refines A {
  function F(): int { 2 } by method { var i := 0; while i < 2 invariant i <= 2 { i := i + 1; } return i; }
  predicate P(x: int) { x > 0 } by method { return 0 < x; }
  function Post ... { if x < 0 then -x else x } by method { r := x; if r < 0 { r := -r; } }
  function G(): int { 2 } by method { return 1 + 1; }
}

// The same functions in a module that refines nothing.
module Control {
  function F(): int { 2 } by method { return 3; }  // error
  function G(): int { 2 } by method { return 1 + 1; }
}
