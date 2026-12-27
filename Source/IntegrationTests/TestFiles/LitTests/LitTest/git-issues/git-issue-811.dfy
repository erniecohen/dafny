// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-type-argument-checks "%s" >> "%t"
// RUN: %verify "%S/Inputs/git-issue-811-positive.dfy" >> "%t"
// RUN: %verify --legacy-type-argument-checks "%S/Inputs/git-issue-811-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/811): the verifier compared function types in type
// arguments by arity only, and checked only the outer type of a conversion or a witness, not the constraints
// of its type arguments.  Each Bad declaration below must be rejected.  The hidden
// --legacy-type-argument-checks restores the old rule, under which only the controls fail.  Values that do
// satisfy the constraints are still accepted (Inputs/git-issue-811-positive.dfy).  See also git-issue-6812.dfy.

datatype Holder<T> = H(f: T)

method Bad(h: Holder<int ~> int>) returns (r: Holder<int ~> nat>) {
  r := h;  // error: h.f may return a negative number
}

method BadNested(h: seq<Holder<int ~> int>>) returns (r: seq<Holder<int ~> nat>>) {
  r := h;  // error
}

method BadArgument(h: Holder<nat ~> int>) returns (r: Holder<int ~> int>) {
  r := h;  // error: h.f may not accept a negative number
}

type BadWitness = s: seq<nat> | |s| == 1 witness [-1]  // error: -1 is not a nat

// The controls must fail under every option
method Control(h: Holder<int>) returns (r: Holder<nat>) {
  r := h;  // error
}

method ControlReachable(h: Holder<int ~> nat>) returns (r: Holder<int ~> nat>)
  ensures false  // error
{
  r := h;
}
