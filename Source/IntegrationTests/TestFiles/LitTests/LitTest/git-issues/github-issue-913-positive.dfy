// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings

// See github-issue-913.dfy. What holds for every order can be proved for an unknown type.

lemma Irreflexive<T>(a: T) ensures !(a decreases to a) {}
lemma Reflexive<T>(a: T) ensures a nonincreases to a {}
lemma StrictIsWeak<T>(a: T, b: T) requires a decreases to b ensures a nonincreases to b ensures a != b {}
lemma TwoTypes<T, U>(a: T, b: U) requires a decreases to b ensures a nonincreases to b {}

lemma Lexicographic<T>(a: T, x: nat)
  requires x > 0
  ensures (a, x decreases to a, x - 1)
  ensures (a, x nonincreases to a, x)
  ensures !(a, x decreases to a, x)
  ensures !(a, x nonincreases to a, x + 1)
{
}

// A longer list is smaller, and a list with an unordered pair of known types is not.
lemma Lengths<T>(a: T)
  ensures (a decreases to a, 1)
  ensures !(a, 1 nonincreases to a)
  ensures !(a, 1 decreases to a, true)
{
}

lemma Definite(x: int) ensures !(x decreases to true) ensures !(true nonincreases to x) {}

// The relation is a function of the two values.
ghost predicate P<T>(a: T, b: T) { a decreases to b }
ghost predicate Q<T>(c: T, d: T) { c decreases to d }
lemma SameRelation<T>(a: T, b: T) ensures P(a, b) == Q(a, b) == (a decreases to b) {}
lemma Congruent<T>(a: T, b: T, c: T) requires P(a, b) && b == c ensures P(a, c) {}

// Where the type is known, so is the order.
lemma AtInt() ensures P(2, 1) {}
lemma FromInt(x: int, y: int) requires P(x, y) ensures x > y && x >= 0 {}
lemma AtBool() ensures P(true, false) {}
lemma AtSet(s: set<int>) requires 3 in s ensures P(s, s - {3}) {}
datatype List = Nil | Cons(tail: List)
lemma AtList(l: List) requires l.Cons? ensures P(l, l.tail) {}
lemma NotAtInt() ensures !P(1, 2) { if P(1, 2) { FromInt(1, 2); } }

abstract module Abstract {
  type A
  lemma Irreflexive(a: A) ensures !(a decreases to a) ensures a nonincreases to a {}
}
module Refined refines Abstract {
  type A = int
  lemma Use() ensures 2 decreases to 1 { Irreflexive(1); }
}

// Termination checks still accept a component of an unknown type only if it stays equal.
function Count<T>(a: T, n: nat): nat decreases a, n { if n == 0 then 0 else 1 + Count(a, n - 1) }
