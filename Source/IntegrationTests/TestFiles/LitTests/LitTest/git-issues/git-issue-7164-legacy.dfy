// RUN: %testDafnyForEachResolver "%s" -- --legacy-autocontracts

// The option restores the old rules of {:autocontracts}, which prove false

trait {:autocontracts} T extends object {
  ghost predicate Valid()
}

class C extends T {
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

method TraitBody()
  ensures false
{
  var c := new C();
  assert c.Valid();
  var t: T := c;
  assert t.Valid();
}

class D {
  constructor () { }
}

class {:autocontracts} ReprType {
  ghost var Repr: set<ReprType>
  var d: D
  ghost predicate Valid() { true }
  constructor () {
    d := new D();
  }
}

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

class {:autocontracts} Generated {
  var e: E?
}

module Base {
  class Cell {
    ghost var Repr: set<object?>
  }

  class {:autocontracts} C {
    ghost predicate Valid() {
      true
    }
  }

  lemma IsValid(c: C)
    requires c.Repr == {c}
    ensures c.Valid()
  {
  }
}

module Refinement refines Base {
  class C ... {
    var cell: Cell?
  }

  lemma InheritedProof(c: C)
    requires c.Repr == {c} && c.cell != null
    ensures false
  {
    IsValid(c);
  }
}
