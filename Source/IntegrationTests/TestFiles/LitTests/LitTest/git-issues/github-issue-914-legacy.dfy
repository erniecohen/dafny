// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --legacy-total-function-values

// The old, unsound rule for the value of a two-state function: see github-issue-914.dfy.

class C { }
twostate predicate P(c: C) { true }
method TwoState() ensures false {
  var c := new C;
  ghost var h := P;
  ghost var b := h(c);
}
