// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// "reveal L" says that the assertion named L holds for the values that its variables had at the assertion.  For an
// out-parameter that changed since, it used the new value, which proved "false".

module OutParameters {
  method Assigned() returns (r: int) {
    r := 0;
    assert L: r == 0;
    r := 1;
    reveal L;
    assert false; // error
  }

  ghost method GhostAssigned() returns (r: int) {
    r := 0;
    assert L: r == 0;
    r := 1;
    reveal L;
    assert false; // error
  }

  method GenericType<T>(a: T, b: T) returns (r: T)
    requires a != b
  {
    r := a;
    assert L: r == a by { }
    r := b;
    reveal L;
    assert false; // error
  }

  method CallAndHavoc() returns (r: int, s: int) {
    r := 0;
    s := 0;
    assert L: r == s == 0;
    r := Any();
    s :| s > 5;
    reveal L;
    assert false; // error
  }

  method Any() returns (r: int)
    ensures r > 5
  {
    r := 6;
  }

  method Bound() returns (r: int) {
    r := 0;
    assert Lambda: (() => r)() == 0;
    assert Quantifier: forall i | 0 <= i < 1 :: i == r;
    assert LetOrdinary: var q := r; q == 0;
    assert LetSuchThat: var q :| q == r; q == 0;
    assert Comprehension: (set i | 0 <= i < 2 && i == r) == {0};
    assert StatementExpression: (assert r < 1; r == 0);
    r := 1;
    if
    case true => reveal Lambda, Quantifier, LetOrdinary; assert false; // error
    case true => reveal LetSuchThat, Comprehension; assert false; // error
    case true => reveal StatementExpression; assert false; // error
  }

  method Loop() returns (r: int) {
    r := 0;
    while r < 5
      invariant r <= 5
    {
      assert L: r < 5;
      r := r + 1;
      reveal L;
      assert r < 5; // error
    }
  }
}

module AssignedExpressions {
  // assigned(x) can change without a change of a Dafny variable
  ghost method Local<T>(a: T) {
    var x: T;
    if !assigned(x) {
      assert L: !assigned(x);
      x := a;
      reveal L;
      assert false; // error
    }
  }

  ghost method OutParameter<T>(a: T) returns (x: T) {
    if !assigned(x) {
      assert L: !assigned(x);
      x := a;
      reveal L;
      assert false; // error
    }
    x := a;
  }

  class C<T> {
    ghost var g: T
    ghost constructor (a: T) {
      if !assigned(g) {
        assert L: !assigned(g);
        g := a;
        reveal L;
        assert false; // error
      }
      g := a;
    }
  }
}

module Old {
  // "old" in the assertion denoted the state of the assertion

  class Cell {
    var f: int
  }

  method OldHeap(c: Cell)
    requires c.f == 0
    modifies c
  {
    c.f := 1;
    assert L: old(c.f) == 0;
    reveal L;
    assert false; // error
  }

  method Fresh() {
    var c := new Cell;
    assert L: fresh(c);
    reveal L;
    assert false; // error
  }

  method Changed(c: Cell)
    requires c.f == 0
    modifies c
  {
    c.f := 1;
    assert L: !unchanged(c);
    reveal L;
    assert false; // error
  }

  twostate predicate Increased(c: Cell)
    reads c
  {
    old(c.f) < c.f
  }

  method TwoState(c: Cell)
    requires c.f == 0
    modifies c
  {
    c.f := 1;
    assert L: Increased(c);
    reveal L;
    assert false; // error
  }

  twostate lemma InTwoStateLemma(c: Cell)
    requires R: old(c.f) == 0 && c.f == 1
  {
    assert L: old(c.f) < c.f by { reveal R; }
    reveal R, L;
    assert false; // error
  }

  method InForall(s: seq<Cell>)
    requires forall c <- s :: c.f == 0
    modifies s
  {
    forall c <- s {
      c.f := 1;
    }
    forall c <- s
      ensures old(c.f) < c.f
    {
      assert L: old(c.f) == 0;
      reveal L;
      assert old(c.f) == 0;
      assert c in s && false; // error
    }
  }

  method ValueOfOld(c: Cell)
    requires R: c.f == 5
    modifies c
    ensures old(c.f) == 5
  {
    c.f := 6;
    assert L: old(c.f) == 5 by { reveal R; }
    c.f := 7;
    reveal L;
  }
}

module OtherState {
  // These were correct before

  class Cell {
    var f: int
  }

  method Local() {
    var x := 0;
    assert L: x == 0;
    x := 1;
    reveal L;
    assert false; // error
  }

  method Heap(c: Cell)
    requires R: c.f == 0
    modifies c
  {
    assert L: c.f == 0 by { reveal R; }
    label Q:
    c.f := 1;
    assert AtLabel: old@Q(c.f) == old(c.f) && c.f == 1;
    c.f := 2;
    reveal R, L, AtLabel;
    assert false; // error
  }

  method LabelInLoop(c: Cell)
    modifies c
  {
    for i := 0 to 5 {
      c.f := i;
      label Q:
      c.f := i + 1;
      assert L: old@Q(c.f) == i && c.f == i + 1;
      c.f := 7;
      reveal L;
      assert false; // error
    }
  }

  datatype D = D(n: nat, m: nat)

  method Patterns(d: D) returns (r: int) {
    var D(x, y) := d;
    r := x;
    assert L: r == x;
    x, r := x + 1, r + 2;
    reveal L;
    assert false; // error
  }

  iterator Iter(p: int, c: Cell) yields (y: int)
    requires R: p == 0 && c.f == 3
    modifies c
    reads c
  {
    y := 0;
    assert L: y == p == |ys| by { reveal R; }
    c.f := 4;
    y := 1;
    yield;
    y := 2;
    reveal R, L;
    assert false; // error
  }
}

module Controls {
  // The revealed fact is still available, also about a value that has changed since

  method ValueAtAssertion(a: int) returns (r: int) {
    r := a;
    var before := r;
    assert L: r % 2 == a % 2 && r == before;
    r := r + 1;
    assert before == a by { reveal L; }
    assert r == a + 1;
  }

  method Unchanged(s: seq<int>) returns (r: int)
    requires |s| > 0
  {
    r := s[0];
    assert L: exists i | 0 <= i < |s| :: s[i] == r by { assert s[0] == r; }
    hide *;
    assert exists i | 0 <= i < |s| :: s[i] == r by { reveal L; }
  }

  method NotRevealed(P: int -> bool) returns (r: int)
    requires R: P(3)
  {
    r := 3;
    assert L: P(r) by { reveal R; }
    if * {
      reveal L;
      assert P(r);
    } else {
      assert P(r); // error: L has not been revealed
    }
  }

  method StillAssigned<T>(a: T) returns (x: T) {
    x := a;
    assert L: assigned(x) && x == a;
    reveal L;
    assert assigned(x);
  }

  method EachIteration(n: nat) returns (r: nat)
    ensures r == n
  {
    r := 0;
    for i := 0 to n
      invariant r == i
    {
      ghost var before := r;
      assert L: r == before == i;
      r := r + 1;
      reveal L;
      assert r == i + 1;
    }
  }
}
