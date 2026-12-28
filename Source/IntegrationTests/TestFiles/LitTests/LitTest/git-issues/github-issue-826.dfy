// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %run "%s" >> "%t"
// RUN: %exits-with 4 %verify --consistent-obligation-checks "%s" >> "%t"
// RUN: %verify "%S/Inputs/github-issue-826-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify --legacy-unchecked-iterator-postconditions "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/826): the ensures clauses of an iterator were not
// checked when its body had no other proof obligation, so Main proved false and ran past the assertion.
// The postconditions now count as obligations, as they do for methods.
// Inputs/github-issue-826-positive.dfy has the same bodies with postconditions that hold.  The hidden
// --legacy-unchecked-iterator-postconditions restores the old, unsound rule, under which only the controls fail.

iterator Empty()
  ensures false // error
{ }

method Main() {
  var it := new Empty();
  var more := it.MoveNext();
  if !more {
    assert false; // follows from the ensures clause of Empty
    print "after assert false\n";
  }
}

iterator Outs(n: int) yields (x: int)
  ensures |xs| == n // error
{ }

iterator Local()
  ensures false // error
{ var x: int; }

iterator GhostLocal()
  ensures false // error
{ ghost var y := 3; }

iterator Block()
  ensures false // error
{ { } }

// Two clauses, of which one holds.
iterator TwoClauses() yields (x: int)
  ensures xs == []
  ensures x == 5 // error
{ }

// Controls, which were reported before: a body with an obligation of its own, and a method.
iterator Yields() yields (x: int)
  ensures |xs| == 2 // error
{ yield 1; }

method Method()
  ensures false // error
{ }
