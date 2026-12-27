// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unguarded-nullary-can-call "%s" >> "%t"
// RUN: %exits-with 0 %run --legacy-unguarded-nullary-can-call "%S/Inputs/github-issue-819-run.dfy" >> "%t"
// RUN: %exits-with 4 %run "%S/Inputs/github-issue-819-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/819): that the precondition of a function without
// parameters holds was taken to say that the function may be used, everywhere, also in the checks of that very
// function.  There it made the postcondition an assumption of its own proof.  Each line marked "error" must be
// reported; the hidden --legacy-unguarded-nullary-can-call reports only those marked "error, also in legacy".

predicate Q(x: int) { true }

function OwnPostcondition(): int
  requires forall x: int :: Q(x)
  ensures OwnPostcondition() == 1 // error
{ 0 }

function Contradiction(): int
  requires forall x: int :: Q(x)
  ensures false // error
{ 0 }

ghost predicate GhostPredicate()
  requires forall x: int :: Q(x)
  ensures GhostPredicate() // error
{ false }

opaque function Opaque(): int
  requires forall x: int :: Q(x)
  ensures Opaque() == 1 // error
{ 0 }

class C {
  static function Static(): int
    requires forall x: int :: Q(x)
    ensures Static() == 1 // error
  { 0 }
}

// The same functions with a parameter, or with a precondition that has no quantifier, were always checked.
function Parameter(n: int): int
  requires forall x: int :: Q(x)
  ensures Parameter(n) == 1 // error, also in legacy
{ 0 }

function NoPrecondition(): int
  ensures NoPrecondition() == 1 // error, also in legacy
{ 0 }

module Positive {
  import opened Definitions

  function One(): int
    requires forall x: int :: Q(x)
    ensures One() == 1
  { 1 }
  opaque function Two(): int
    requires forall x: int :: Q(x)
    ensures Two() >= 1
  { 2 }
  function Hidden(): int
    requires forall x: int :: R(x)
    ensures Hidden() == 3
  { 3 }

  method Call()
  {
    var one := One();
    assert one == 1 == One();
    assert Two() >= 1;
    reveal Two();
    assert Two() == 2;
  }

  // A function value can be called where its precondition is known to hold.
  method Value() {
    var one := One;
    if one.requires() {
      assert one() == 1;
      assert one() == One() by { assert forall x: int :: Q(x); }
    }
    var two := Two;
    if two.requires() {
      assert two() >= 1;
    }
    var hidden := Hidden;
    if hidden.requires() {
      assert hidden() == 3;
      assert false; // error, also in legacy
    }
  }

  method Requires(f: () -> int)
    requires f == One
  {
    assert f() == 1;
  }

  method Control() {
    var one := One();
    assert one == 2; // error, also in legacy
  }
}

module Definitions {
  predicate Q(x: int) { true }
  ghost predicate R(x: int)
}
