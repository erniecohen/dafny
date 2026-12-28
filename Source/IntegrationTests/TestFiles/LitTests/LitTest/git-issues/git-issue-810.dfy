// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --consistent-obligation-checks "%s" >> "%t"
// RUN: %exits-with 4 %verify --additional-axioms "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-postcondition-self-calls "%s" >> "%t"
// RUN: %verify "%S/Inputs/git-issue-810-positive.dfy" >> "%t"
// RUN: %verify --legacy-postcondition-self-calls "%S/Inputs/git-issue-810-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/810): while checking a function's
// postconditions, the verifier assumed in some places that the function may be called with its own
// arguments, which gave it the postconditions being checked.  Each function marked "error" must be
// rejected.  The hidden --legacy-postcondition-self-calls restores the old, unsound rule, under which
// the functions marked "control" still fail.  See also git-issue-6405.dfy and git-issue-6783.dfy, and
// Inputs/git-issue-810-positive.dfy for postconditions that must still verify.

datatype W = W(v: int) {
  const c: int := v
}

// The reproducer: the right-hand side of a constant
function Const(n: int): W
  ensures Const(n).c == 0
  ensures false  // error
{ W(0) }

// The constraint of a :|
function SuchThat(): int
  ensures var x: int :| x == SuchThat(); true
  ensures false  // error
{ 1 }

// The precondition of a lambda
function Lambda(n: int): int
  ensures ((x: int) requires Lambda(n) == 0 => x).requires(0)  // error
{ 1 }

// The well-formedness of a postcondition
function Positive(x: int): int
  requires x > 0
{ x }

function WellFormedness(n: int): int
  ensures var r := WellFormedness(n); Positive(r) > 0  // error: precondition of Positive
{ 1 }

// An override
trait T {
  function Override(n: int): int
    ensures var t: T := this; ((x: int) requires t.Override(n) == 0 => x).requires(0)
}

class C extends T {
  function Override(n: int): int { 1 }  // error: postcondition of T.Override
}

// The controls
function ControlPlain(n: int): int
  ensures ControlPlain(n) == 0  // control
{ 1 }

function ControlFalse(n: int): int
  ensures var x: int :| x == 5; x == 5
  ensures false  // control
{ 1 }

function Good(n: int): int
  ensures Good(n) == 1
{ 1 }

lemma ControlUse()
  ensures false  // control
{
  var a := Good(1);
}
