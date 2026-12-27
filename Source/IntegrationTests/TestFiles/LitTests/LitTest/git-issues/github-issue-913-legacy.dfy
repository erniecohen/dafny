// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --legacy-opaque-decreases-to

// The old, unsound rule for `decreases to` over an unknown type: see github-issue-913.dfy.

ghost predicate P<T>(a: T, b: T) { a decreases to b }
lemma Unknown<T>(a: T, b: T) ensures !P(a, b) {}
lemma False() ensures false { Unknown<int>(2, 1); assert P<int>(2, 1); }
