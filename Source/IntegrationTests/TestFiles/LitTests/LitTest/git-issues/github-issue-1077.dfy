// RUN: %verify --bprint:"%t.bpl" "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t.bpl" "%S/Inputs/github-issue-1077.check"
// RUN: %verify --legacy-such-that-allocation --bprint:"%t.legacy.bpl" "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t.legacy.bpl" "%S/Inputs/github-issue-1077-legacy.check"
// RUN: %diff "%s.expect" "%t"

// The values that ":|" chooses are allocated, so the check that they exist must ask for allocated ones.  Where the check
// guessed a value for "x" and quantified over "c", "c" lost that condition if "x" was declared before it.

class C { }

ghost predicate P(c: C)

method GuessedFirst(d: C)
  requires P(d)
{
  ghost var x: int, c: C :| x == 3 && P(c);
}

method GuessedLast(d: C)
  requires P(d)
{
  ghost var c: C, x: int :| x == 3 && P(c);
}
