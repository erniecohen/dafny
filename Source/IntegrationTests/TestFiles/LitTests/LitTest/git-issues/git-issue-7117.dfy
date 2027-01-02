// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --relax-definite-assignment
// RUN: %verify --relax-definite-assignment --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// An assumption variable starts as "true". So its type must be "bool", not a subset type of "bool".

type False = b: bool | !b witness false
type Any = b: bool | true
type Synonym = bool

method SubsetType() {
  ghost var {:assumption} a: False; // error
  assert false;
}

method TrivialSubsetType() {
  ghost var {:assumption} a: Any; // error
}

method TypeSynonym(x: int) {
  ghost var {:assumption} a: Synonym;
  a := a && x == x;
  ghost var {:assumption} b;
  b := b && x == x;
}
