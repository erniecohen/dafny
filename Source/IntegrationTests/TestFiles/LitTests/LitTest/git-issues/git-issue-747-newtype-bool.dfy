// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Issue 747, item 3: the guard uses a cast from a newtype over bool.
newtype Flag = bool

newtype NestedFlag = b: Flag | true {
  function IncrementIfSet(x: int): int {
    var b := this as Flag;
    if b as bool then x + 1 else x
  }
}

method Check(b: NestedFlag, x: int) {
  var y := b.IncrementIfSet(x);
  assert (b ==> y == x + 1) && (!b ==> y == x);
}

method WrongValue(b: NestedFlag, x: int) {
  assert b.IncrementIfSet(x) == x; // fails when b is true
}

method NonVacuous(b: NestedFlag, x: int) {
  assert b.IncrementIfSet(x) >= x;
  assert false;
}
