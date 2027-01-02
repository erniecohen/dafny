// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// A calc statement with at most one line checks no step, so nothing is known after it.

method OneLine(x: int) {
  assert (calc < { x; x + 1; } x < x + 1);
  assert (calc < { x; } false); // error
}

ghost function InPostcondition(x: int): int
  ensures (calc < { x; } false) // error
{
  0
}

ghost function InBody(x: int): (r: int)
  ensures r > 0 // error
{
  (calc < { x; } 0)
}

method InBlockByProof(x: int) {
  assert (assert true by { calc < { x; } } false); // error
}

method NoLine(x: int) {
  assert (calc { } false); // error
}

ghost predicate P(x: int)

lemma {:axiom} PHolds(x: int)
  ensures P(x)

ghost function TwoLines(x: int): (r: int)
  ensures P(x)
{
  (calc ==> { true; { PHolds(x); } P(x); } 0)
}

method TwoLinesProveOnlyTheirConclusion(x: int) {
  assert (calc <= { x; x + 1; } false); // error
}
