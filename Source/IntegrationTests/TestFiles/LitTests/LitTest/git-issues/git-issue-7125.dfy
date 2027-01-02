// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// What {:autocontracts} requires of a field Repr that the class declares

class D {
  constructor () { }
}

class {:autocontracts} Compiled {
  var Repr: set<object?> // error: the assignments that are added to the constructor are ghost
  ghost predicate Valid() { true }
  constructor () { }
}

class {:autocontracts} Constant {
  ghost const Repr: set<object?> := {}
  var d: D
  ghost predicate {:autocontracts false} Valid() { true }
  constructor () { // error: the constant is assigned
    d := new D();
  }
  method M() { // error: the constant is assigned
    d := new D();
  }
}

class {:autocontracts} ConstantNotAssigned { // fine, nothing is added to these bodies
  ghost const Repr: set<object?>
  ghost predicate Valid() { true }
  constructor {:autocontracts false} () {
    Repr := {this};
  }
  method M() {
  }
}
