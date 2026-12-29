// Checked by ../github-issue-816.dfy: comprehensions, quantifiers and witnesses inside `old` that have to verify.

class C { var f: int constructor() { f := 0; } }
function Id(o: C): C { o }

method OldObjects(s: set<C>, c: C)
  requires c in s && forall o | o in s :: o.f == 5
  modifies s
{
  c.f := 6;
  assert old(forall o | o in s :: o.f == 5);
  assert old(c.f) == 5;
  ghost var S := old(set o | o in s && o.f == 5);
  assert c in S;
  assert S == s;
  ghost var m := old(map o | o in s :: o.f);
  assert m.Keys == s && m[c] == 5;
  assert old(exists o :: o in s && o.f == 5);
}

method NewObjectsAreLeftOut(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var S := old(if c.f == c.f then (set o: C | o in s) else {});
  assert S == {c};
  assert old(c.f == c.f && forall o: C | o in s :: o == c);
}

method Values(s: set<int>, c: C) modifies c {
  c.f := c.f + 1;
  ghost var S := old(set i | i in s && i < c.f);
  assert forall i | i in s && i + 1 < c.f :: i in S;
}

method Labels(s: seq<C>) requires |s| > 0 && forall o | o in s :: o.f == 5 modifies s[0] {
  label L:
  s[0].f := 6;
  assert old@L(forall o | o in s :: o.f == 5);
  assert old@L(forall i | 0 <= i < |s| :: s[i].f == 5);
  assert old@L(s[0].f) == 5;
}

twostate predicate Grew(s: set<C>) reads s { forall o | o in s :: old(o.f) <= o.f }

twostate function OldLow(s: set<C>): set<C> reads s { old(set o | o in s && o.f < 3) }

method TwoState(s: set<C>, c: C) requires c in s && c.f == 1 modifies c {
  c.f := 7;
  assert Grew(s);
  assert c in OldLow(s);
}

method Witness(c: C, d: C) requires c.f == 3 modifies c {
  c.f := 4;
  ghost var g := old(c.f + (var o: C :| o == d; 0));
  assert g == 3;
  ghost var h := old(var o: C :| o == c && o.f == 3; o.f);
  assert h == 3;
}

method Condition(c: C) {
  var d := new C();
  ghost var s := {c, d};
  ghost var b := old(c.f == c.f && var b: bool :| b && !(exists o: C {:trigger Id(o)} :: Id(o) == d); b);
  assert b;
  ghost var S := old(if c.f == c.f then var R: set<C> :| R == (set o: C | o in s); R else {});
  assert S == {c};
  ghost var T := var R: set<C> :| R == old(if c.f == c.f then (set o: C | o in s) else {}); R;
  assert T == {c};
}

ghost function Copy(s: set<C>): set<C> { var S: set<C> :| S == (set o: C | o in s); S }

method ConditionInFunction(c: C, s: set<C>) requires c.f == 0 modifies c {
  c.f := 1;
  assert old(c.f == 0 && Copy(s) == s);
  ghost var S := old(if c.f == 0 then Copy(s) else {});
  assert S == s == Copy(s);
}

ghost function Sum(n: nat): nat { if n == 0 then 0 else n + Sum(n - 1) }

method Induction(c: C) modifies c {
  c.f := c.f + 1;
  assert old(c.f == c.f && forall n: nat {:induction n} :: 2 * Sum(n) == n * (n + 1));
}
