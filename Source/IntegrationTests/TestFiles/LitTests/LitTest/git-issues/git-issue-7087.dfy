// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The compiled code evaluates the arguments of a constructor with a co-recursive call when they are first used. By then,
// the heap may have changed. So a compiled function that reads the heap makes no co-recursive calls.

codatatype Stream = Cons(head: int, tail: Stream)

class C {
  var x: int
}

function G(c: C, b: bool): Stream
  reads if b then {c} else {}
{
  if b then Cons(c.x, H(c)) else Cons(0, Zeros()) // error
}

function H(c: C): Stream { Cons(1, G(c, false)) }

// A ghost function is not evaluated.

ghost function GhostG(c: C, b: bool): Stream
  reads if b then {c} else {}
{
  if b then Cons(c.x, GhostH(c)) else Cons(0, GhostH(c))
}

ghost function GhostH(c: C): Stream { Cons(1, GhostG(c, false)) }

function Zeros(): Stream { Cons(0, Zeros()) }

function NoReads(c: C, n: int): Stream { Cons(n, NoReads(c, n + 1)) }
