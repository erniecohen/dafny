// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-assumed-inhabitants "%s" >> "%t"
// RUN: %exits-with 0 %run --legacy-assumed-inhabitants "%S/Inputs/github-issue-818-run.dfy" >> "%t"
// RUN: %exits-with 4 %run "%S/Inputs/github-issue-818-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/818): a variable whose type may have no values
// was assumed to have one, and what followed verified vacuously, where Dafny checked
//   - the body of a 'forall' expression that it then assumes (module Forall),
//   - the right-hand side of a pattern declaration (module Pattern),
//   - the default value of the variable, a parameter (module Default),
//   - a binding guard, outside the branch that the guard selects (module Guard), and
//   - the specification of a method with such an out-parameter (module Result).
// Each line marked "error" must be reported; the hidden --legacy-assumed-inhabitants reports only those
// marked "error, also in legacy".  The unmarked declarations are positive controls: they need the type of the
// variable where it does have a value.

module Types {
  type Empty = x: int | false witness *
  type Pos = x: int | x > 0 witness 1
  type MaybePos = x: int | x > 0 witness *
  class Cell {
    var data: int
    constructor () { }
  }
}

module Forall {
  import opened Types

  function Requires(n: int): int
    requires forall x: Empty {:nowarn} :: x == x
  { 1 / n } // error: division by zero

  function OwnPostcondition(n: int): int
    requires forall x: Empty {:nowarn} :: x == x
    ensures OwnPostcondition(n) == 1 // error
  { 0 }

  // This function and the next lemma proved false.
  ghost function SomeValue<A(!new)>(): int
    requires forall x: A {:nowarn} :: x == x
    ensures exists x: A {:nowarn} :: x == x // error
  { 0 }
  lemma False()
    ensures false
  {
    var _ := SomeValue<Empty>();
    assert exists x: Empty {:nowarn} :: x == x;
  }

  method MethodRequires(n: int)
    requires forall x: Empty {:nowarn} :: x == x
    requires 1 / n == 1 // error: division by zero
  { }

  method MethodEnsures(n: int)
    ensures (forall x: Empty {:nowarn} :: x == x) && (n == 0 || n != 0)
    ensures n != 0 ==> 1 / (n - n) == 0 // error: division by zero
  { assume {:axiom} false; }

  function P(x: int): bool requires x > 0 { true }

  // The body of the quantifier is still checked for the values of the type, and what it says is still known.
  function Positive(s: set<MaybePos>, c: set<Cell>, n: int): int
    requires forall x: MaybePos | x in s :: P(x)
    requires forall x: Cell | x in c :: x.data == n
    requires n in s
    reads c
  { 1 / n }

  function BodyIsChecked(n: int): int
    requires forall x: MaybePos {:nowarn} :: 1 / (x - 1) >= 0 // error, also in legacy: division by zero
  { 0 }

  function Existential(n: int): int
    requires exists x: MaybePos {:nowarn} :: x == n
  { 1 / n }

  function NonemptyControl(n: int): int
    requires forall x: Pos {:nowarn} :: x == x
  { 1 / n } // error, also in legacy: division by zero
}

module Pattern {
  import opened Types
  datatype Ghostly<T> = Ghostly(t: T, ghost u: int)
  datatype Option<T> = None | Some(value: T)

  method Pair() returns (r: int)
    ensures r == 1
  {
    var (a: Empty, b: int) := (0, 1); // error: 0 is not an Empty
    r := 0;
  }

  method Datatype(o: Option<int>) returns (r: int)
    requires o.Some?
    ensures r == 1
  {
    var Some(a: Empty) := o; // error: o.value is not an Empty
    r := 0;
  }

  ghost method GhostPair() {
    ghost var Ghostly(a: MaybePos, b) := Ghostly(-1, 1); // error, also in legacy: -1 is not a MaybePos
  }

  method Positive(o: Option<MaybePos>, p: (Cell, int))
    requires o.Some?
  {
    var Some(a) := o;
    assert a > 0;
    var (c: Cell, i) := p;
    assert c != null as Cell?;
    var j := c.data;
    var (d: MaybePos, e: int) := (5, 6);
    assert d == 5 && e == 6;
    assert false; // error, also in legacy
  }
}

module Default {
  import opened Types

  method Method(e: Empty := 0) returns (r: int) // error: 0 is not an Empty
    ensures r == 1
  { r := 0; }

  lemma Lemma(n: int, e: Empty := n) { } // error: n is not an Empty

  function Function(e: Empty := 0): int { 0 } // error: 0 is not an Empty

  twostate function TwoState(e: Empty := 0): int { 0 } // error: 0 is not an Empty

  least predicate Least(e: Empty := 0) { true } // error: 0 is not an Empty

  datatype Datatype = Ctor(e: Empty := 0) // error: 0 is not an Empty

  iterator Iterator(e: Empty := 0) { } // error: 0 is not an Empty

  class Class {
    constructor (e: Empty := 0) { } // error: 0 is not an Empty
  }

  method TwoDefaults(a: Empty := 0, b: Empty := 0) { } // error: 0 is not an Empty; what follows is not reached

  // The first default value mentions the second parameter, which is therefore checked first.
  method Mentions(a: Empty := b, b: Empty := 0) { } // error: 0 is not an Empty

  // The well-formedness of a default value may use the type of the parameters that it mentions.
  method Positive(n: MaybePos, d: int := 10 / n, p: MaybePos := n + 1, q: int := 10 / p, r: int := 10 / s, s: MaybePos := p)
    requires 10 / p >= 0 && 10 / s >= 0
  { assert p > 0; }
  function PositiveFunction(c: Cell, d: Cell := c, i: int := d.data): int
    reads d
  { d.data }
  datatype PositiveDatatype = PositiveDatatype(n: MaybePos, p: MaybePos := n, i: int := 10 / p)

  method Control(p: MaybePos := 1) { assert false; } // error, also in legacy
}

module Guard {
  import opened Types

  // This lemma and the next one proved false.
  lemma SomeValue<A(!new)>()
    ensures exists x: A {:nowarn} :: x == x // error
  {
    if x: A {:nowarn} :| x == x { }
  }
  lemma False()
    ensures false
  { SomeValue<Empty>(); }

  method If() {
    if x: Empty {:nowarn} :| x == 3 {
      assert false;
    } else {
      assert false; // error
    }
  }

  method AfterIf() {
    if x: Empty {:nowarn} :| x == 3 { }
    assert false; // error
  }

  method IfCase(b: bool) {
    if
    case x: Empty {:nowarn} :| x == 3 => assert false;
    case b => assert false; // error
    case !b =>
  }

  method Positive(s: set<MaybePos>, cells: set<Cell>, n: int)
    modifies cells
  {
    if x: MaybePos {:nowarn} :| x == n {
      assert n > 0;
    }
    if x: MaybePos :| x in s {
      assert x > 0;
      var i := 0;
      while i < 3 { i := i + 1; }
      assert x > 0;
    }
    if c: Cell :| c in cells {
      c.data := 3;
    }
    if
    case x: MaybePos :| x in s && x < 7 => assert 0 < x < 7;
    case true =>
  }
}

module Result {
  import opened Types

  method DefaultOfAnother(p: Pos := -1) returns (e: Empty) // error: -1 is not a Pos
    decreases *
  { while true decreases * { } }

  method Requires(n: int) returns (e: Empty)
    requires 1 / n == 1 // error: division by zero
    decreases *
  { while true decreases * { } }

  twostate lemma Lemma(n: int) returns (e: Empty)
    requires 1 / n == 1 // error: division by zero
  { assume {:axiom} false; }

  method Positive(c: Cell) returns (p: MaybePos, d: Cell)
    modifies c
    ensures 10 / p == 10
    ensures d.data == 3
  { p := 1; d := c; c.data := 3; }

  method Control(n: int) returns (p: MaybePos)
    ensures 10 / (p - 1) == 10 // error, also in legacy: division by zero
  { assume {:axiom} false; }
}
