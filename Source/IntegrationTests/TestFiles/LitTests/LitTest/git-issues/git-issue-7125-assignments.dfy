// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The assignments that {:autocontracts} adds are checked against the type of a Repr that the class declares

class D {
  constructor () { }
}

class {:autocontracts} WrongElement {
  ghost var Repr: set<WrongElement>
  var d: D
  ghost predicate Valid() { true }
  constructor () { // error: d is not a WrongElement
    d := new D();
  }
}

class HasNull {
  ghost var Repr: set<object?>
  constructor ()
    ensures Repr == {null}
  {
    Repr := {null};
  }
}

class {:autocontracts} NonNullElement {
  ghost var Repr: set<object>
  var h: HasNull
  ghost predicate {:autocontracts false} Valid()
    reads this, Repr
  {
    this in Repr
  }
  constructor {:autocontracts false} (h: HasNull)
    ensures Valid() && Repr == {this} && this.h == h
  {
    this.h := h;
    Repr := {this};
  }
  method Update() { // error: h.Repr contains null
    h := new HasNull();
  }
}

class {:autocontracts} Good {
  ghost var Repr: set<object>
  var d: D
  ghost predicate Valid() { true }
  constructor () {
    d := new D();
  }
  method Update()
    ensures d in Repr
  {
    d := new D();
  }
}

method TestGood() {
  var g := new Good();
  g.Update();
  assert g.Valid();
  assert false; // error
}
