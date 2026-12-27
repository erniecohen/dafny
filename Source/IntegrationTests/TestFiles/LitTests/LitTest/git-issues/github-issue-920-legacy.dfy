// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --legacy-total-function-values

// The old, unsound rule for the value of an {:autoReq} function: see github-issue-920.dfy.

function G(x: int): int requires x > 0 { x }
function {:autoReq} F(x: int): int { G(x) }
method AutoReq() ensures false {
  ghost var h := F;
  ghost var b := h(0);
}
