// Postconditions that call their function, and verify with or without the self-call allowance of
// https://github.com/erniecohen/dafny/issues/810.
datatype W = W(v: int) {
  const c: int := v
}

function Const(n: int): W
  ensures Const(n).c == n
{ W(n) }

function Matched(n: nat): W
  ensures match Matched(n) { case W(v) => v >= 0 }
{ W(n) }

// Calls with other arguments keep their CanCall
function SuchThatOther(n: nat): nat
  decreases n
  ensures n > 5 ==> var x: nat :| x == SuchThatOther(5); x == 5
{ n }

function Body(n: nat): nat
  ensures Body(n) >= n
{
  if n == 0 then 0 else
    var g := (i: nat) requires i < n && Body(n - 1) >= i => i + 1;
    g(n - 1)
}

function Spec(n: nat): nat
  ensures Spec(n) > 0
  ensures n > 0 ==> ((i: nat) requires i == 0 || Spec(n - 1) > 0 => i).requires(1)
{ n + 1 }

// The facts that the postcondition depends on are stated first
function Positive(x: int): int
  requires x > 0
{ x }

function WellFormedness(n: int): int
  ensures var r := WellFormedness(n); r > 0 && Positive(r) > 0
{ 1 }

// The CanCall of the constraint of a :| in a method
predicate Five(x: int) { x == 5 }

method SuchThatInMethod() {
  assert Five(5);
  var z := Positive(var x :| Five(x); x);
}

// A :| in a function's body, seen by a caller
function Pick(n: nat): nat
  requires Small(n)
{
  var x: nat :| Small(x) && x == n; x
}

predicate Small(y: int) { y < 10 }

method UsePick() {
  assert Small(3);
  assert Pick(3) == 3;
}

trait T {
  function Override(n: int): int
    ensures Override(n) >= n
}

class C extends T {
  function Override(n: int): int
    ensures Override(n) >= n
  { n + 1 }
}
