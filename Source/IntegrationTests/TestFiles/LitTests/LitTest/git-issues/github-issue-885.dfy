// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// The verifier replaces the bound variables of a lambda expression and of a quantifier before it checks the body. In
// the statements of that body, the replacement dropped the "ensures" and "modifies" clauses of opaque blocks, and whole
// "for" loops.

ghost predicate P(b: bool)
  requires b
  ensures b
{ true }

lemma Same(x: int) ensures x == x { }

class Cell { ghost var f: int }

// Clauses are checked

method LambdaEnsures() {
  var g := () => (assert true by { opaque ensures 0 == 1 { } } 0); // error
}

method QuantifierEnsures() {
  assert forall x: int :: (assert true by { opaque ensures 0 == 1 { } } true); // error
}

method NestedBlock() {
  var g := () => (assert true by { { opaque ensures 0 == 1 { } } } 0); // error
}

method InsideIf() {
  var g := (x: int) => (assert true by { if x > 0 { opaque ensures x > 1 { } } } 0); // error
}

method NestedOpaque() {
  var g := (x: int) => (assert true by { opaque ensures x == x { opaque ensures x == 1 { } } } 0); // error
}

// Clauses mention the variables that are replaced

method Bound() {
  var g := (x: int) requires x > 3 => (assert x > 2 by { opaque ensures x > 2 { } } x);
}

method BoundWrong() {
  var g := (x: int) requires x > 3 => (assert x > 4 by { opaque ensures x > 4 { } } x); // error
}

method BoundLocal() {
  var g := (x: int) => (assert x + 1 > x by { ghost var y := x; opaque ensures y == x + 1 { y := y + 1; } assert y > x; } x);
}

method Generic<T(==)>(t: T) {
  var g := (x: T) requires x == t => (assert P(x == t) by { opaque ensures x == t { var y := x; assert y == t; } } x);
}

method Quantifier() {
  assert forall x: int :: x > 3 ==> (assert P(x > 2) by { opaque ensures x > 2 { } } true);
}

// The block hides what its clauses do not mention

method Hides() {
  var g := (x: int) => (assert true by {
    ghost var y := x;
    opaque ensures y >= x { y := y + 1; }
    assert y >= x;
    assert y == x + 1; // error
  } x);
}

// "modifies" clauses are kept, and "old" in the block is the old state of the method

method Modifies(c: Cell, s: set<Cell>)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := (d: Cell) requires c.f == 1 reads c => (assert true by {
    opaque modifies {d} - {d} { assert P(old(c.f) == 0); }
  } 0);
}

method ModifiesOld(c: Cell, s: set<Cell>)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => (assert true by {
    opaque modifies s - s { assert P(old(c.f) == 1); } // error
  } 0);
}

method ModifiesTooMuch(c: Cell) {
  var g := (d: Cell) => (assert true by { opaque modifies d { } } 0); // error
}

// Loops

method ForLoop(n: nat) {
  var g := (x: int) => (assert true by {
    for i := 0 to n invariant x <= i { Same(i); } // error
  } 0);
}

method ForLoopBody(n: nat) {
  var g := (x: int) => (assert true by {
    for i := 0 to n { assert i != x; } // error
  } 0);
}

method ForLoopEffect() {
  var g := (x: int) => (assert true by {
    ghost var j := x;
    for i := 0 to 3 invariant j == x + i { j := j + 1; }
    assert j == x + 3;
    assert j == x; // error
  } 0);
}

method ForLoopDown(n: nat) {
  var g := (x: nat) => (assert true by {
    ghost var j := 0;
    for i := x downto 0 invariant j == x - i { j := j + 1; }
    assert j == x;
  } 0);
}

method ForLoopGeneric<T(==)>(s: seq<T>) {
  assert forall t: T :: t in s ==> (assert exists i :: 0 <= i < |s| && s[i] == t by {
    for i := 0 to |s| invariant t in s[i..] || exists j :: 0 <= j < i && s[j] == t { }
  } true);
}

method WhileLoop() {
  var g := (x: int) => (assert true by {
    ghost var j := 0;
    while j < x invariant j == 0 { j := j + 1; } // error
  } 0);
}

// Statements for which the replacement crashed

datatype Result = Ok(value: int) | Err {
  predicate IsFailure() { Err? }
  function PropagateFailure(): Result { this }
  function Extract(): int requires Ok? { value }
}

method AssignOrReturn() {
  var g := (x: int) => (assert true by { var y :- assert Ok(x); assert y == x; } 0);
}

method AssignOrReturnWrong() {
  var g := (x: int) => (assert true by {
    var y :- assert if x == 0 then Err else Ok(x); // error
  } 0);
}

method Breaks() {
  var g := (x: int) => (assert true by {
    label Block: {
      if x == 3 { break Block; }
      assert x != 3;
    }
    ghost var j := 0;
    while j < 10 invariant j <= 10 {
      j := j + 1;
      if j == 5 { continue; }
      if j == x { break; }
      assert j != 5;
    }
    label Outer: for i := 0 to 10 {
      while true decreases 0 { break Outer; }
    }
    assert j == 10 || j == x;
    assert j == 10; // error
  } 0);
}

// A loop without a body may change the variables that it mentions

method LoopWithoutBody(n: nat) {
  var g := (x: int) => (assert true by {
    ghost var j := 0;
    while j < x invariant j <= 10
    assert j <= 10;
    assert j == 0; // error
  } 0);
}

method ForLoopWithoutBody(n: nat) {
  var g := (x: int) => (assert true by {
    ghost var j := 0;
    for i := 0 to n invariant j <= 10
    assert j <= 10;
    assert j == 0; // error
  } 0);
}

// Both bounds of a loop are outside the scope of its index variable

method ForLoopBounds() {
  var g := (x: nat) => (assert true by {
    ghost var j := 0;
    for i := 0 to x invariant j == i { j := j + 1; }
    assert j == x;
    for x := x to x + 2 invariant j == x { j := j + 1; }
    assert j == x + 2;
    assert j == x; // error
  } 0);
}
