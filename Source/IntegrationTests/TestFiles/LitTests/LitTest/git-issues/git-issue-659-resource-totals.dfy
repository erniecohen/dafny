// RUN: %verify --cores 2 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 "%S/Inputs/git-issue-659-resource-totals-negative.dfy" > "%t.negative"
// RUN: %OutputCheck --file-to-check "%t.negative" "%s"
// RUN: %verify --type-system-refresh:false --general-newtypes:false --cores 2 "%s" > "%t.legacy"
// RUN: %diff "%s.expect" "%t.legacy"
// RUN: %exits-with 4 %verify --type-system-refresh:false --general-newtypes:false --cores 2 "%S/Inputs/git-issue-659-resource-totals-negative.dfy" > "%t.negative.legacy"
// RUN: %OutputCheck --file-to-check "%t.negative.legacy" "%s"
// CHECK: assertion might not hold
// CHECK: assertion might not hold
// CHECK: 1 verified, 2 errors

// The boundary above int.MaxValue is covered with synthetic statistics in unit
// tests. These real-solver checks retain positive, negative and vacuity controls.
lemma {:isolate_assertions} ResourceReporting(x: int)
{
  assert x + 0 == x;
  assert x + 1 > x;
}
