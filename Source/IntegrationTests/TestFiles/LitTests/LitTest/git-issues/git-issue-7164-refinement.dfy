// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// If a refining module adds a field to a class with {:autocontracts}, or members to the type of a field, then Valid()
// and the methods with an inherited body may change.  They, and the inherited proofs that depend on them, are checked.

abstract module Base {
  class E {
    var x: int
    ghost var Repr: set<object?>

    ghost predicate Valid()
      requires x > 0
      reads this
    {
      true
    }
  }

  class Cell {
    ghost var Repr: set<object?>

    ghost predicate Valid()
      reads this, Repr
    {
      this in Repr && null !in Repr
    }

    constructor ()
      ensures Valid() && fresh(Repr)
    {
      Repr := {this};
    }
  }

  class Plain {
    constructor () { }
  }
}

abstract module WellFormed refines Base {
  class {:autocontracts} C {
    ghost predicate Valid() { // error (in WellFormedRefinement): precondition of e.Valid()
      true
    }
  }
}

module WellFormedRefinement refines WellFormed {
  class C ... {
    var e: E?
  }
}

abstract module Proof refines Base {
  class {:autocontracts} C {
    ghost predicate Valid() {
      true
    }
  }

  lemma IsValid(c: C)
    requires c.Repr == {c}
    ensures c.Valid()
  { // error (in ProofRefinement): c.cell need not be in c.Repr
  }

  lemma FromValid(c: C)
    requires c.Valid()
    ensures c in c.Repr
  { // fine in ProofRefinement
  }
}

module ProofRefinement refines Proof {
  class C ... {
    var cell: Cell?
  }

  lemma Contradiction(c: C)
    requires c.Repr == {c} && c.cell != null
    ensures false
  {
    IsValid(c);
  }
}

module ProofNoNewField refines Proof {
  class C ... {
    var n: nat
  }

  lemma Test(c: C)
    requires c.Repr == {c}
    ensures c.Valid()
  {
    IsValid(c);
  }
}

abstract module Body refines Base {
  class {:autocontracts} C {
    ghost predicate {:autocontracts false} Valid()
      reads this, Repr
    {
      true
    }

    method M()
      requires Repr == {this}
      modifies this
      ensures Repr == {this}
    { // error (in BodyRefinement): the added statement adds p to Repr
    }
  }
}

module BodyRefinement refines Body {
  class C ... {
    var p: Plain?
  }
}

// Here, the refining module does not mention the class whose Valid() changes
abstract module Copied refines Base {
  class {:autocontracts} C {
    var p: Plain?

    ghost predicate Valid() {
      true
    }
  }

  lemma IsValid(c: C)
    requires c.Repr == {c, c.p} && c.p != null
    ensures c.Valid() || c.Repr == {}
  { // error (in CopiedRefinement): c.p.Valid() does not hold
  }
}

module CopiedRefinement refines Copied {
  class Plain ... {
    ghost var Repr: set<object?>

    ghost predicate Valid() {
      false
    }
  }
}

// The module of the proof is not the one that adds the field
module Exact refines Base {
  class {:autocontracts} C {
    ghost predicate Valid() {
      true
    }
  }
}

module ExactRefinement refines Exact {
  class C ... {
    var cell: Cell?
  }
}

abstract module Client {
  import X : Exact

  lemma IsValid(c: X.C)
    requires c.Repr == {c}
    ensures c.Valid()
  { // error (in ClientOfRefinement): c.cell need not be in c.Repr
  }
}

module ClientOfRefinement refines Client {
  import X = ExactRefinement
}

module ClientOfBase refines Client { // fine
  import X = Exact
}

// A refinement that initializes the new field
module Initialized {
  import opened Base2 = Exact

  class {:autocontracts} C {
    var cell: Cell
    constructor () {
      cell := new Cell();
    }
    method Renew() {
      cell := new Cell();
    }
  }

  method Test() {
    var c := new C();
    c.Renew();
    assert c.Valid() && c.cell.Valid();
    assert false; // error
  }
}

// The refining module mentions the class, so the inherited Valid() gets conjuncts for new fields only, and p is not new
abstract module Mentioned refines Base {
  class {:autocontracts} C {
    var p: Plain?

    ghost predicate Valid() {
      true
    }
  }

  lemma IsValid(c: C)
    requires c.Repr == {c, c.p} && c.p != null
    ensures c.Valid() || c.Repr == {}
  { // fine, also in MentionedRefinement
  }
}

module MentionedRefinement refines Mentioned {
  class Plain ... {
    ghost var Repr: set<object?>

    ghost predicate Valid() {
      false
    }
  }

  class C ... {
  }
}

// A postcondition of the inherited predicate
module Postcondition refines Base {
  class {:autocontracts} C {
    ghost predicate Valid()
      ensures Repr == {this} ==> Valid() // error (in PostconditionRefinement): cell need not be in Repr
    {
      true
    }
  }
}

module PostconditionRefinement refines Postcondition {
  class C ... {
    var cell: Cell?
  }
}

// Nothing changes here, so nothing is verified again
abstract module Unchanged refines Mentioned {
}
