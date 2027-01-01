// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/1131): an expression that is translated twice in one
// Boogie procedure declared the labels, bound variables and case variables of its statements twice.

datatype Option<T> = None | Some(value: T)
predicate A(y: int) { true }
function Id(b: bool): bool { b }

ghost predicate LoopInAssertBy() {
  assert (assert true by { while true decreases 1 { break; } } true) by { }
  true
}

method LabelsInAssertBy(n: int) {
  assert (assert true by { label L: if n == 3 { break L; } } true) by { }
  assert (assert true by {
      var i := 0;
      label Outer: while i < 3 { i := i + 1; while true decreases 1 { if i == 2 { continue Outer; } break; } }
      assert i == 3;
    } true) by { }
}

ghost predicate ForallInAssertBy() {
  assert (assert true by { forall y: int | A(y) ensures A(y) { } assert A(4); } true) by { }
  true
}

method MatchInAssertBy(o: Option<Option<int>>) {
  assert (assert true by {
      match o { case Some(Some(z)) => assert o.value.value == z; case Some(None) => case None => assert o.None?; }
    } true) by { }
}

lemma InCalc(o: Option<int>) {
  calc {
    Id(true);
    == {}
    Id(assert true by { while true decreases 1 { break; } } true);
    == {}
    Id(assert true by { forall y: int | A(y) ensures A(y) { } } true);
    == {}
    Id(assert true by { match o { case Some(z) => assert o.value == z; case None => } } true);
    == {}
    Id(true);
  }
}

function WithPrecondition(x: nat): int
  requires (assert true by { label L: { } while true decreases 1 { break; } forall y: int | A(y) ensures A(y) { } } x > 0)
{ 0 }
function {:autoReq} CopiedPrecondition(x: nat): int { WithPrecondition(x) + WithPrecondition(x + 1) }

// Each translation is still checked. Below, the case variable has another value in the second match, and the
// statements after a loop or a jump are reached.

method WrongAfterMatch(n: int) {
  assert (assert true by { match Some(n) { case Some(z) => assert z == n; case None => } } true) by { }
  assert (assert true by { match Some(n) { case Some(z) => assert z == n + 1; case None => } } true) by { } // error
}

method WrongAfterLoop() {
  assert (assert true by { while true decreases 1 { break; } } false) by { } // error
}

method WrongAfterLabel(n: int) {
  assert (assert true by { label L: if n == 3 { break L; } assert n == 3; } true) by { } // error
}

method WrongAfterForall() {
  assert (assert true by { forall y: int | A(y) ensures A(y) { } } true) by { }
  assert false; // error
}

method WrongCopiedPrecondition() {
  var y := CopiedPrecondition(0); // error
}
