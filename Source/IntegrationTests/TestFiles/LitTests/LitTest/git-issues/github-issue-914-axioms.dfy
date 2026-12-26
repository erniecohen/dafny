// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --additional-axioms

// See github-issue-914.dfy. In the state in which a method starts, the previous state and the current one are the same,
// and the precondition of a two-state function's value needs the fact that a heap succeeds itself. That fact is given
// with --additional-axioms. Without the option, these calls can be written as calls of the function.

class C { }
twostate predicate P(c: C) { true }
twostate predicate Any<T>(t: T) { true }

method AtStart(c: C) {
  assert P.requires(c);
  ghost var h := P;
  ghost var b := h(c);
}

method Instance() {
  ghost var h := Any<int>;
  ghost var b := h(3);
}

// The value is total for this type argument.
method Total() {
  ghost var h: int -> bool := Any<int>;
  assert h(4);
}
