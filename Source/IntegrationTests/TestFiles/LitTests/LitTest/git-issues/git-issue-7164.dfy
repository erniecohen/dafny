// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The Valid() that {:autocontracts} generates is verified: that it is well-formed, and overrides the one of a trait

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

class {:autocontracts} Generated { // error: precondition of e.Valid()
  var e: E?
}

trait T extends object {
  ghost var x: int
  ghost predicate Valid()
    reads this
    ensures Valid() ==> x == 5
}

class {:autocontracts} Override extends T { // error (x2): does not provide the postcondition, or the decreases clause
}

class Good {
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

class {:autocontracts} GoodGenerated { // fine
  var g: Good
  constructor () {
    g := new Good();
  }
}

method TestGoodGenerated() {
  var c := new GoodGenerated();
  assert c.Valid() && c.g.Valid() && c.g in c.Repr;
  assert false; // error
}
