// RUN: %verify "%s" > "%t"
// RUN: %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --legacy-unchecked-refined-auto-req "%s" >> "%t"
// RUN: %verify --refinement-extends "%S/Inputs/github-issue-994-accepted.dfy" >> "%t"
// RUN: %run "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// See github-issue-994.dfy.  Uses of {:autoReq} with refinement that are accepted.

abstract module A {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int requires x != 0
  function {:autoReq} g(x: int): int { f(x) } // inferred here, and kept in the refining modules
  function k(x: int): int requires x > 3
  function {:autoReq} free(x: int): int
  method M() returns (r: int) { r := f(1) + g(2) + k(4) + free(0); }
}
module B refines A {
  // The precondition of the refined module covers what the body needs.
  function {:autoReq} f(x: int): int { Div(x) }
  function {:autoReq} k(x: int): int { Div(x) }
  function {:autoReq} free(x: int): int { if x == 0 then 1 else Div(x) }
  // A new function has no inherited callers, so its precondition is inferred.
  function {:autoReq} n(x: int): int { Div(x) + f(x) }
  method N() returns (r: int) { r := n(1) + g(1) + k(5); }
}
module C refines B {
  method P() returns (r: int) { r := n(1) + f(2) + g(3); }
}

// {:autoReq} still adds preconditions to the terms of quantifiers, which are not preconditions of the function.
abstract module Quantifier0 {
  function Div(x: int): int requires x != 0 { 10 / x }
  ghost predicate {:autoReq} q()
  lemma L() ensures q() == q() { }
}
module Quantifier1 refines Quantifier0 {
  ghost predicate {:autoReq} q() { forall x :: Div(x) == Div(x) }
}

method Main() {
  var r := C.M();
  print r, "\n";
  r := C.N();
  print r, "\n";
  r := C.P();
  print r, "\n";
}
