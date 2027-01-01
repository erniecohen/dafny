// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A loop of a method that only calls lemmas does not change the heap, also if the method has a modifies clause.
// With --additional-axioms, only the assertions marked "error" fail.

class Cell {
  var data: int
  ghost var ghostData: int
}

class Other {}

lemma Nothing() {}
lemma NeedsZero(c: Cell)
  requires c.data == 0
{}
lemma Pick() returns (r: int) { r := 0; }
ghost method GhostMethod() {}
method Fresh() returns (o: Other) { o := new Other; }

method Reported(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    i := i + 1;
  }
  assert c.data == 0;
  assert false; // error
}

method OtherStatements(c: Cell, n: nat)
  modifies c
  requires c.data == 0
{
  label Before:
  for i := 0 to n {
    var j := 0;
    while
      decreases 3 - j
      case j < 3 =>
        forall k: int { Nothing(); }
        forall k: int ensures k == k { Nothing(); }
        calc { j; { Nothing(); } j; }
        assert true by { Nothing(); }
        ghost var picked, other: int :| picked == other;
        picked := Pick();
        var r := *;
        if r == 0 { break; }
        match r { case 1 => Nothing(); case _ => }
        j := j + 1;
    assert c.data == 0;
  }
  assert c.data == 0;
  assert old(allocated(c)) && old@Before(c.data) == c.data;
  assert false; // error
}

// Inside "old", the precondition of a lemma is about the old heap.

method InOld(c: Cell)
  modifies c
  requires c.data == 0
{
  c.data := 1;
  assert old(
    assert true by {
      var i := 0;
      while i < 2 {
        NeedsZero(c);
        i := i + 1;
      }
      NeedsZero(c);
      assert i == 0; // error
    }
    true);
  assert c.data == 1;
  assert false; // error
}

lemma InOldOfLemma(c: Cell)
  requires c.data == 0
{
  assert old(
    assert true by {
      var i := 0;
      while i < 2 {
        NeedsZero(c);
        i := i + 1;
      }
      NeedsZero(c);
      assert false; // error
    }
    true);
}

// The loops below may change the heap, or their omitted parts may, so nothing is assumed of them.

method CallsGhostMethod(c: Cell, s: set<Other>)
  modifies c
  requires forall o: Other :: allocated(o) ==> o in s
{
  var i := 0;
  while i < 1 {
    GhostMethod();
    i := i + 1;
  }
  assert forall o: Other :: allocated(o) ==> o in s; // error
}

method Allocates(c: Cell, s: set<Other>)
  modifies c
  requires forall o: Other :: allocated(o) ==> o in s
{
  var i := 0;
  while i < 1 {
    Nothing();
    var o := new Other;
    i := i + 1;
  }
  assert forall o: Other :: allocated(o) ==> o in s; // error
}

method Returns(c: Cell, s: set<Other>) returns (r: Other?)
  modifies c
  requires forall o: Other :: allocated(o) ==> o in s
{
  var i := 0;
  while i < 1 {
    Nothing();
    if * { return new Other; }
    i := i + 1;
  }
  assert forall o: Other :: allocated(o) ==> o in s; // error
  r := null;
}

method AssignsField(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    c.data := 1;
    i := i + 1;
  }
  assert c.data == 0; // error
}

method AssignsElement(a: array<int>)
  modifies a
  requires a.Length == 1 && a[0] == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    a[0] := 1;
    i := i + 1;
  }
  assert a[0] == 0; // error
}

method AssignsLemmaResult(c: Cell)
  modifies c
  requires c.ghostData == 0
{
  var i := 0;
  while i < 1 {
    c.ghostData := Pick();
    i := i + 1;
  }
  assert c.ghostData == 0; // error
}

method AssignsSuchThat(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    c.data :| assume {:axiom} 0 <= c.data;
    i := i + 1;
  }
  assert c.data == 0; // error
}

method Modifies(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    modify c;
    i := i + 1;
  }
  assert c.data == 0; // error
}

method ModifiesWithBody(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    modify c { c.data := 1; }
    i := i + 1;
  }
  assert c.data == 0; // error
}

method AssignsForall(a: array<int>)
  modifies a
  requires a.Length == 1 && a[0] == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    forall k | 0 <= k < 1 { a[k] := 1; }
    i := i + 1;
  }
  assert a[0] == 0; // error
}

method HasOpaqueBlock(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    opaque modifies c { }
    i := i + 1;
  }
  assert c.data == 0; // error
}

method InnerWithoutBody(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    i := i + 1;
    var j := 0;
    while j < 1
      invariant c.data == c.data
  }
  assert c.data == 0; // error
}

method InnerForWithoutBody(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1 {
    Nothing();
    i := i + 1;
    for j := 0 to 1
      invariant c.data == c.data
  }
  assert c.data == 0; // error
}

method WithoutBody(c: Cell)
  modifies c
  requires c.data == 0
{
  var i := 0;
  while i < 1
    invariant c.data == c.data
  assert c.data == 0; // error
}

iterator Iterator(c: Cell)
  modifies c
{
  c.data := 0;
  var i := 0;
  while i < 1 {
    Nothing();
    i := i + 1;
  }
  assert c.data == 0; // error
}

iterator IteratorThatYields(c: Cell)
  yields (y: int)
  modifies c
{
  c.data := 0;
  var i := 0;
  while i < 1 {
    yield;
    i := i + 1;
  }
  assert c.data == 0; // error
}
