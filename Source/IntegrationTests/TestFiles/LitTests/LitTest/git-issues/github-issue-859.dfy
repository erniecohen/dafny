// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/859): a recursive call in a lambda, or in a statement,
// in the default value of a datatype constructor's parameter crashed the verifier.

module Recursive {
  class Object {}

  datatype Body = Body(n: int, h: int -> int := (x: int) => F(n)) // error: recursive
  function F(n: int): int {
    Body(n).h(0)
  }

  datatype Requires = Requires(n: int, h: int --> int := (x: int) requires G(n) == 0 => 0) // error: recursive
  ghost function G(n: int): int {
    if Requires(n).h.requires(0) then 1 else 0
  }

  datatype Reads = Reads(n: int, h: int ~> int := (x: int) reads H(n) => 0) // error: recursive
  ghost function H(n: int): set<Object> {
    if Reads(n, x => 0).h(0) == 0 then {} else {}
  }

  datatype Statement = Statement(n: int, k: int := (assert I(n) == I(n); 3)) // error: recursive
  function I(n: int): int {
    Statement(n).k
  }

  datatype Direct = Direct(n: int, k: int := J(n)) // error: recursive
  function J(n: int): int {
    Direct(n).k
  }

  datatype Nested = Nested(n: int, h: int -> int -> int := (x: int) => (y: int) => K(n)) // error: recursive
  function K(n: int): int {
    Nested(n).h(0)(0)
  }
}

module NotRecursive {
  function Twice(n: int): int { 2 * n }

  datatype Body = Body(n: int, h: int -> int := (x: int) => Twice(n) + x)
  datatype Statement = Statement(n: int, k: int := (assert Twice(n) == n + n; 3))

  method Use() {
    assert Body(5).h(1) == 11;
    assert Statement(5).k == 3;
    assert Body(5).h(1) == 12; // error
  }
}

// The lambdas in the default values of a function's parameters are not affected
module FunctionParameter {
  function F(n: nat, h: int -> int := (x: int) => if n == 0 then 0 else F(n - 1, y => y)): int {
    h(0)
  }
}
