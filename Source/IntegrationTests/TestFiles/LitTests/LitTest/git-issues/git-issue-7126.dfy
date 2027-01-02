// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// {:autocontracts} does not give a body to a Valid() without one in a trait, since a type that extends the trait may
// override it with a body that contradicts the generated one.

trait {:autocontracts} Declared extends object {
  ghost predicate Valid()
}

class C extends Declared {
  constructor ()
    ensures Repr == {this, null}
  {
    Repr := {this, null};
  }

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && null in Repr
  }
}

method TestDeclared() {
  var c := new C();
  assert c.Valid();
  var t: Declared := c;
  assert t.Valid();
  assert false; // error
}

// Without a Valid() in the trait, the attribute adds one, which has no body either
trait {:autocontracts} Added extends object {
}

class D extends Added {
  constructor ()
    ensures Repr == {this}
  {
    Repr := {this};
  }

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    false
  }
}

method TestAdded() {
  var d := new D();
  var t: Added := d;
  assert !t.Valid();
  assert false; // error
}

// A body that the user writes still gets the conjuncts
trait {:autocontracts} WithBody extends object {
  ghost predicate Valid() {
    true
  }
}

lemma TestWithBody(t: WithBody)
  requires t.Valid()
  ensures t in t.Repr && null !in t.Repr
{
}

// So does a body that a refining module gives to the predicate
abstract module Base {
  class Cell {
    ghost var Repr: set<object?>

    ghost predicate Valid()
      reads this, Repr
    {
      this in Repr && null !in Repr
    }
  }

  trait {:autocontracts} T extends object {
    var cell: Cell?
    ghost predicate Valid()
  }
}

module Refinement refines Base {
  trait T ... {
    ghost predicate Valid() {
      true
    }
  }

  lemma TestRefined(t: T)
    requires t.Valid() && t.cell != null
    ensures null !in t.Repr && t.cell in t.Repr && t.cell.Valid()
  {
  }

  lemma TestVacuity(t: T)
    requires t.Valid()
    ensures false // error
  {
  }
}
