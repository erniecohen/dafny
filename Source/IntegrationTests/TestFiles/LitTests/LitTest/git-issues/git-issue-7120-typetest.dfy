// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// A type test may look at all of its operand. So if the operand is a recursive call, or contains one, then no call of the
// same cluster is co-recursive. (The old resolver allows such a type test only for reference types.)

codatatype Stream = Cons(head: bool, tail: Stream)
type NotSecond = s: Stream | !s.tail.head witness *

ghost function F(n: nat): Stream {
  Cons(n == 1 && F(n - 1) is NotSecond, F(n + 1)) // error
}

ghost function Zeros(): Stream { Cons(false, Zeros()) }
ghost function {:abstemious} ByTypeTest(s: Stream): Stream { Cons(s is NotSecond, s) }

ghost function G(n: nat): Stream decreases n, 0 {
  Cons(n == 1, Cons(n > 0 && ByTypeTest(H(n - 1)).head, G(n + 1))) // error
}

ghost function H(n: nat): Stream ensures true decreases n, 1 { G(n) }

lemma False()
  ensures false
{
  assert F(0).tail == F(1);
}
