// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// The specification of a prefix lemma must have the type arguments of the specification of its extreme lemma.

type One = x: int | x == 0

ghost function Id<T>(t: T): T { t }

least predicate Q<T(!new)>(y: T) { exists t: T :: Id(t) != y }

least lemma Parentheses(y: One)
  requires (Q<int>(y)) // the prefix lemma must keep the type argument
  ensures false // error
{
}

least lemma NoParentheses(y: One)
  requires Q<int>(y)
  ensures false // error
{
}

method Main()
  ensures false
{
  assert Q<int>(0) by {
    assert Id(1) != 0;
  }
  Parentheses(0);
}
