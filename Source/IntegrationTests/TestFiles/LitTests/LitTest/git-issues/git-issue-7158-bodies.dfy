// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --reads-clauses-on-methods
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --reads-clauses-on-methods --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// Type arguments are checked also in the by-method body of a function, and in the reads clause of a method.

type Empty = x: int | false witness *

ghost function Any<X(00)>(): (x: X) { var x: X :| true; x }

lemma Nonempty<X(00)>()
  ensures exists x: X :: true
{
  var x := Any<X>();
}

function F(): (r: int)
  ensures r == 0
{
  0
} by method {
  ghost var e := Any<Empty>(); // error: nonempty
  assert false;
  return 1;
}

ghost function Objects<X(00)>(): set<object> { {} }

method M()
  reads Objects<Empty>() // error: nonempty
{
}

function Valid(): (r: int)
{
  0
} by method {
  ghost var e := Any<int>();
  return 0;
}

method ValidReads()
  reads Objects<int>()
{
}
