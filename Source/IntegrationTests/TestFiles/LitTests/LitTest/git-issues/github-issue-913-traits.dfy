// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --allow-warnings --error-limit:0 "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --trait-rank-decreases --allow-warnings --error-limit:0 "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// See github-issue-913.dfy. A trait that is not a reference type, with two type arguments that can become equal.

trait Tr<X> { }
datatype D extends Tr<int> = Leaf | Node(d: D)

ghost predicate N<T, U>(a: Tr<T>, b: Tr<U>) { a nonincreases to b }
lemma Unknown<T, U>(a: Tr<T>, b: Tr<U>) ensures !N(a, b) {}  // error
lemma Use(t: Tr<int>) ensures false { Unknown<int, int>(t, t); assert N<int, int>(t, t); }

ghost predicate P<T>(a: T, b: Tr<int>) { a decreases to b }
lemma UnknownT<T>(a: T, b: Tr<int>) ensures !P(a, b) {}  // error

lemma Same<T>(a: Tr<T>, b: Tr<T>) requires a == b ensures a nonincreases to b ensures !(a decreases to b) {}
