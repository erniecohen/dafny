// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-calc-wellformedness --legacy-resolver-checks "%s" >> "%t"
// RUN: %verify "%S/Inputs/git-issue-808-positive.dfy" >> "%t"
// RUN: %verify --legacy-calc-wellformedness "%S/Inputs/git-issue-808-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/808): in a calculation that concludes with
// "<==", the verifier assumed that the first line is well-formed and never checked it, which proved
// false.  Each Bad method below must be rejected.  The hidden --legacy-calc-wellformedness restores the
// old, unsound order; Bad, which has no "<==" step, verifies only with --legacy-resolver-checks as well.
// Well-formed calculations still verify (Inputs/git-issue-808-positive.dfy).  See also git-issue-6784.dfy.

function G(n: nat): int
  requires n < 100
{ 1 }

// The reproducer: the default operator is "<==", because the last line is "true"
method Bad()
  ensures false
{
  calc { G(200) > 0 && 1 == 2; == true; }  // error: precondition of G
}

// Each line is checked, whatever its position relative to the "<==" steps
method BadFirst() {
  calc { G(200) > 0; <==> G(200) > 0; <== 2 == 2; }  // error (second line): precondition of G
}

method BadSubsetArgument(k: int) {
  calc { G(k) == G(k); <== k == k; }  // errors: k may be negative, or 100 or more
}

method BadPrefixOfForwardSteps() {
  calc { G(200) > 0; ==> true; }  // error: precondition of G (also reported by the old order)
}

// The controls: a reachable false assertion after a well-formed calculation must fail
method Control()
  ensures false  // error
{
  calc { G(2) > 0; == true; }
}

// A line may rely on the line below a "<==", but the calculation then says nothing unless that line holds
method ControlGuardedLine()
  ensures false  // error
{
  calc { G(200) > 0; <==> G(200) > 0; <== 1 == 2; }
}

method ControlStep(x: int) {
  calc { x > 0; <== x > 5; <== x > 3; }  // error: the last step does not hold
}
