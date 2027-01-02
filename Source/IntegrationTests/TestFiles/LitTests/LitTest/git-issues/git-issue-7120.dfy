// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// A recursive call is destructed indefinitely if the value of an expression may depend on all of its result.
// Then no call of the same cluster is co-recursive, and each call must terminate.

codatatype Stream = Cons(head: bool, tail: Stream) {
  const second: bool := tail.head
  predicate Second() { tail.head }
}
datatype Box = Box(s: Stream) {
  const second: bool := s.tail.head
}
codatatype Numbers = Number(n: int, rest: Numbers) {
  const next: int := n + 1
}
trait HasThird {
  ghost predicate Third()
}

ghost function Zeros(): Stream { Cons(false, Zeros()) }
ghost function {:abstemious} Copy(s: Stream): Stream { Cons(s.head, s.tail) }

// In each of the following functions, the first element of F(1) is the negation of itself, or would differ from
// that of the zeros exactly if it is that of the zeros.

ghost function Member(): Numbers { Number(Member().next, Number(0, Member())) } // error

ghost function MemberFunction(n: nat): Stream {
  Cons(n == 1 && !MemberFunction(n - 1).Second(), MemberFunction(n + 1)) // error
}

ghost function DatatypeMember(n: nat): Stream {
  Cons(n == 1 && !Box(DatatypeMember(n - 1)).second, DatatypeMember(n + 1)) // error
}

ghost function Pattern(n: nat): Stream {
  Cons(n == 1 && (match Pattern(n - 1) case Cons(_, Cons(b, _)) => !b), Pattern(n + 1)) // error
}

ghost function Application(n: nat): Stream {
  Cons(n == 1 && ((s: Stream) => !s.tail.head)(Application(n - 1)), Application(n + 1)) // error
}

ghost function Abstemious(n: nat): Stream {
  Cons(n == 1 && !Copy(Abstemious(n - 1)).tail.head, Abstemious(n + 1)) // error
}

ghost function SequenceEquality(n: nat): Stream {
  Cons(n == 1 && [SequenceEquality(n - 1)] == [Zeros()], SequenceEquality(n + 1)) // error
}

ghost function InSet(n: nat): Stream {
  Cons(n == 1 && InSet(n - 1) in {Zeros()}, InSet(n + 1)) // error
}

ghost function MapKey(n: nat): Stream {
  Cons(n == 1 && map[MapKey(n - 1) := true] == map[Zeros() := true], MapKey(n + 1)) // error
}

ghost function Cardinality(n: nat): Stream {
  Cons(n == 1 && |{Cardinality(n - 1), Zeros()}| < 2, Cardinality(n + 1)) // error
}

// Even this equality looks at the elements.
ghost function EmptySequence(n: nat): Stream {
  Cons(n > 0 && [EmptySequence(n - 1)] != [], Cons(false, EmptySequence(n + 1))) // error
}

lemma False()
  ensures false
{
  assert MemberFunction(0).tail == MemberFunction(1);
}

// The following calls are fine, because their results are destructed only as far as they are known to be constructed,
// or just stored, or because the calls return values without codatatypes.

ghost function Destructed(n: nat): Stream {
  Cons(n > 0 && !Destructed(n - 1).head, Cons(false, Destructed(n + 1)))
}

ghost function Length(n: nat): Stream {
  Cons(n > 0 && |[Length(n - 1)]| < 2, Length(n + 1))
}

datatype Option = None | Some(value: int)

ghost function Options(n: nat): (set<Option>, Stream) {
  ({None}, OptionStream(n))
}

ghost function OptionStream(n: nat): Stream {
  Cons(n > 0 && None in OptionSet(n - 1), OptionStream(n + 1))
}

ghost function OptionSet(n: nat): set<Option> {
  if n == 0 then {None} else OptionSet(n - 1)
}

ghost function Interleave(s: Stream, t: Stream): Stream {
  Cons(s.head, Interleave(t, s.tail))
}

ghost function CopyAll(n: nat): Stream {
  Cons(n % 2 == 0, CopyAll(n + 1))
}

ghost function Matched(s: Stream): Stream {
  Cons(s.head, match s case Cons(_, t) => Matched(t))
}
