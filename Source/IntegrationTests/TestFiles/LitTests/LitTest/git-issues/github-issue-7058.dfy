// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --reads-clauses-on-methods

// A call in a clause may be used only where what makes the clause well-formed is known to hold

function F(x: int): nat
  requires 0 < x
{
  if 0 < x then 0 else F(x) + 1 // not defined for 0
}

function Objects(n: nat): set<object> { {} }

method Modifies(x: int)
  requires 0 < x
  modifies Objects(F(x))
{
}

method ModifiesCaller()
  ensures false
{
  Modifies(0); // error (twice): the precondition; the modifies clause is not known, since F(0) is not defined
  assert false;
}

method Reads(x: int)
  requires 0 < x
  reads Objects(F(x))
{
}

method ReadsCaller()
  reads {}
{
  Reads(0); // error (twice): the precondition; the reads clause is not known
}

method Decreases(x: int)
  requires 0 < x
  decreases F(x), x
{
  Decreases(0); // error (twice): the precondition; the termination metric is not known
}

twostate lemma TwoState(x: int)
  requires 0 < x
  decreases F(x), x
{
  TwoState(0); // error (twice): the precondition; the termination metric is not known
}

class Cell {
  var data: int
}

twostate lemma Labeled(c: Cell, n: nat)
  requires 0 < old(c.data)
  decreases F(old(c.data)), n
{
  label L:
  if 0 < n {
    Labeled@L(c, n - 1); // error (twice): c.data may be 0 at L
  }
}

twostate lemma ValidLabeled(c: Cell, n: nat)
  requires 0 < old(c.data) && 0 < c.data
  decreases F(old(c.data)), n
{
  label L:
  if 0 < n {
    ValidLabeled@L(c, n - 1);
  }
}

predicate Positive(x: int) {
  0 < x
}

function G(x: int): nat
  requires Positive(x)
{
  0
}

method ValidPredicate(x: int)
  requires Positive(x)
  modifies Objects(G(x))
{
  if Positive(x - 1) {
    ValidPredicate(x - 1);
  }
}

method ValidPredicateCaller()
{
  ValidPredicate(1);
}

method LoopEntry() {
  var x := 0;
  while x < 0
    invariant 0 < x // error: does not hold on entry
    invariant F(x) == 0
    decreases F(x) - x
  {
    x := x + 1;
  }
}

method LoopDecreases() {
  var x := 1;
  while 0 < x
    invariant 0 < x // error: not maintained
    decreases F(x), x // and so the clause is not known to decrease
  {
    x := 0;
  }
}

method Valid(x: int)
  requires 0 < x
  decreases F(x), x
{
  if 1 < x {
    Valid(x - 1);
  }
  Modifies(x);
  var i := x;
  while 1 < i
    invariant 0 < i
    invariant F(i) == 0
    decreases F(i), i
  {
    i := i - 1;
  }
}

predicate Sorted(s: seq<int>, n: nat)
  requires n <= |s|
{
  n < 2 || (s[n - 2] <= s[n - 1] && Sorted(s, n - 1))
}

function Left(s: seq<int>, n: nat): nat
  requires n <= |s| && Sorted(s, n)
{
  |s| - n
}

method ValidNested(s: seq<int>)
  requires Sorted(s, |s|)
{
  var n := 0;
  while n < |s|
    invariant n <= |s|
    invariant Sorted(s, n)
    invariant Left(s, n) == |s| - n
    decreases Left(s, n)
  {
    SortedPrefix(s, |s|, n + 1);
    n := n + 1;
  }
}

lemma SortedPrefix(s: seq<int>, n: nat, k: nat)
  requires k <= n <= |s| && Sorted(s, n)
  ensures Sorted(s, k)
{
  if k < n {
    SortedPrefix(s, n - 1, k);
  }
}

// For other expressions, the invariants are antecedents

method LoopEntryMatch(b: bool)
  requires b
{
  var x := 0;
  while x < 0
    invariant 0 < x // error: does not hold on entry
    invariant match b case true => F(x) == 0 case false => true
  {
    x := x + 1;
  }
}

method LoopEntryDecreasesMatch(b: bool)
  requires b
{
  var x := 0;
  while x < 0
    invariant 0 < x // error: does not hold on entry
    decreases match b case true => F(x) - x case false => 0
  {
    x := x + 1;
  }
}

method LoopDecreasesMatch(b: bool)
  requires b
{
  var x := 1;
  while 0 < x
    invariant 0 < x // error: not maintained
    decreases match b case true => F(x) case false => 0, x
  {
    x := 0;
  }
}

method ValidMatch(b: bool, x: int)
  requires 0 < x
{
  var i := x;
  while 1 < i
    invariant 0 < i
    invariant match b case true => F(i) == 0 case false => true
    decreases match b case true => F(i) case false => 0, i
  {
    i := i - 1;
  }
}

// The calls in the precondition of a called function are allowed too, where that is so

function Half(x: int): int
  requires Positive(x)
{
  x / 2
}

method ValidPreconditionCall(x: int)
  requires 0 < x
{
  var i := x;
  while 1 < i
    invariant 0 < i
    invariant Half(i) <= i
    decreases Half(i), i
  {
    i := i - 1;
  }
}
