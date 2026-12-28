// Checked by ../github-issue-813.dfy: what a `forall` statement that calls a lemma has to conclude.

class C { var f: int constructor() { f := 0; } }
ghost predicate P(i: int) { true }
ghost predicate Q(c: C) { true }

twostate lemma Grew(c: C, i: int)
  requires old(c.f) < c.f
  ensures P(i) && old(c.f) + 1 <= c.f
{
}

method OldOfMethod(c: C) modifies c {
  c.f := c.f + 1;
  forall i | 0 <= i < 3 { Grew(c, i); }
  assert P(1);
  assert old(c.f) + 1 <= c.f;
}

method OldAtLabel(c: C) modifies c {
  c.f := 0;
  label L:
  c.f := 1;
  forall i | 0 <= i < 3 { Grew@L(c, i); }
  assert P(1);
  assert old@L(c.f) + 1 <= c.f;
}

// The conclusion, and not only the check of the call, has to give the postcondition.
twostate lemma {:axiom} Opaque(c: C, i: int, k: int)
  ensures P(i) && old(c.f) + k < c.f + i

method UsesConclusion(c: C) modifies c {
  c.f := *;
  forall i | 0 <= i < 3 { Opaque(c, i, 7); }
  assert P(1);
  assert old(c.f) + 7 < c.f + 1;
}

method UsesConclusionAtLabel(c: C) modifies c {
  c.f := *;
  label L:
  c.f := *;
  forall i | 0 <= i < 3 { Opaque@L(c, i, 7); }
  assert P(1);
  assert old@L(c.f) + 7 < c.f + 1;
}

lemma {:axiom} OpaqueArgument(a: int, i: int)
  ensures P(i) && a < i

method OldArgument(c: C) modifies c {
  c.f := *;
  forall i | 0 <= i < 3 { OpaqueArgument(old(c.f), i); }
  assert P(1);
  assert old(c.f) < 1;
}

// `old` in the postcondition of a one-state lemma is the state before the call.
lemma SameState(c: C, i: int)
  ensures P(i) && old(c.f) == c.f && unchanged(c)
{
}

method OneStateLemma(c: C) modifies c {
  c.f := 1;
  forall i | 0 <= i < 3 { SameState(c, i); }
  assert P(1);
}

// The objects allocated at the statement are covered.
lemma {:axiom} AboutObject(c: C)
  ensures Q(c) && c.f == 5

method Objects(s: set<C>, d: C) requires d in s {
  var e := new C();
  forall c: C { AboutObject(c); }
  assert Q(d) && Q(e);
  assert d.f == 5 && e.f == 5;
}

method ObjectsInSet(s: set<C>, d: C) requires d in s {
  forall c | c in s { AboutObject(c); }
  assert Q(d);
  assert d.f == 5;
}

// Automatic induction on a two-state lemma.
ghost function Sum(n: nat): nat { if n == 0 then 0 else n + Sum(n - 1) }

twostate lemma Induction(c: C, new d: C, n: nat)
  requires old(c.f) == 0 && fresh(d)
  ensures old(c.f) == 0 && fresh(d)
  ensures 2 * Sum(n) == n * (n + 1)
{
}
