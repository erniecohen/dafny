// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// A function without a precondition can be called for all arguments that have the types of the parameters, but not for others.
// Each function below says something false of other arguments.

function Natural(n: nat): nat {
  if 0 <= n then 0 else Natural(n) + 1
}

class Cell {
  constructor () { }

  function Existing(): nat
    reads this
  {
    if this as object? != null then 0 else Existing() + 1
  }
}

type Empty = x: int | false witness *

function FromEmpty(x: Empty): nat {
  FromEmpty(x) + 1
}

function Objects(n: nat): set<object> { {} }

method Argument(x: int)
  requires 0 <= x
  modifies Objects(Natural(x))
{
}

method ArgumentCaller() {
  Argument(-1); // error (twice): the precondition; the modifies clause is not known
}

method LetArgument(x: int)
  requires 0 <= x
  modifies var n: nat := x; Objects(Natural(n))
{
}

method LetArgumentCaller() {
  LetArgument(-1); // error (twice)
}

method Receiver(c: Cell?)
  requires c != null
  modifies Objects(c.Existing())
{
}

method ReceiverCaller() {
  Receiver(null); // error (twice)
}

method LoopArgument() {
  var x := -1;
  while x < -1
    invariant 0 <= x // error: does not hold on entry
    invariant Natural(x) == 0
    decreases Natural(x)
  {
  }
}

method LoopReceiver() {
  var c: Cell? := null;
  while false
    invariant c != null // error: does not hold on entry
    invariant c.Existing() == 0
    decreases c.Existing()
  {
  }
}

method LoopUnassigned(b: bool)
  requires !b
{
  ghost var x: Empty;
  while false
    invariant b // error: does not hold on entry
    invariant FromEmpty(x) == 0
    decreases FromEmpty(x)
  {
  }
}

method Valid(c: Cell, s: seq<Cell>)
{
  Argument(1);
  LetArgument(1);
  Receiver(c);
  var x, d: Cell? := 0, c;
  label L:
  while x < 10
    invariant 0 <= x
    invariant Natural(x) == 0
    invariant d != null
    invariant d.Existing() == 0
    invariant forall e :: e in s ==> e.Existing() == 0
    invariant old@L(allocated(d)) && old@L(d.Existing()) == 0
  {
    x := x + 1;
  }
}
