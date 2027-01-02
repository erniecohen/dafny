// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// A labeled precondition of a two-state lemma is about the two states of the lemma, also if it is revealed in "old"

class C {
  var x: int
}

twostate lemma Old(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1 // error: P is about the current state
{
  var _ := old(reveal P; c.x);
}

twostate lemma OldBy(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1 // error: P is about the current state
{
  var _ := old(assert true by { reveal P; } c.x);
}

twostate lemma Contradiction(c: C)
  requires P: c.x == 1
  requires Q: old(c.x) == 0
{
  var _ := old(assert false by { reveal P, Q; } c.x); // error: P and Q are about different states
}

twostate lemma Valid(c: C)
  requires P: c.x == 1
  requires Q: old(c.x) == 0
  ensures old(c.x) == 0 && c.x == 1
{
  var _ := old(assert c.x == 0 by { reveal Q; } c.x);
  var _ := old(reveal P; reveal Q; c.x);
}

twostate lemma ValidBoth(c: C)
  requires P: old(c.x) == 0 && c.x == 1
  ensures old(c.x) == 0 && c.x == 1
{
  var _ := old(reveal P; c.x);
}

lemma ValidOneState(c: C)
  requires P: c.x == 1
  ensures c.x == 1
{
  var _ := old(reveal P; c.x);
}
