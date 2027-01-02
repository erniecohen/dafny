// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// A return statement in a statement expression would leave the enclosing lemma before the checks that follow. So
// the contradiction in the postcondition of L would not be found.

lemma L()
  ensures (assert false by { return; } true) && (var y: int :| y != y; y != y) // error
{
}

lemma False()
  ensures false
{
  var x := (assert true by { return; } 0); // error
  assert false;
}

twostate lemma TwoState()
  ensures (assert false by { return; } true) // error
{
}

ghost method GhostMethod()
  ensures (assert false by { return; } true) // error
{
}

lemma Nested()
  ensures (assert (assert false by { return; } true) by { return; } true) // error, twice
{
}

lemma CalcHint()
  ensures (calc {
    true;
    == {
      assert false by { return; } // error
    }
    true;
  } true)
{
}

lemma ForallStatement()
{
  var x := (forall y: int ensures false { return; } 0); // error
}

lemma Caller()
  ensures false
{
  L();
}

lemma Valid(x: int) {
  if x == 0 {
    return;
  }
  var y := (assert x != 0 by { if x == 1 { assert x > 0; } } 1 / x);
  return;
}
