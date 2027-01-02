// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

class C {
  var x: int
}

twostate lemma Old(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1
{
  var _ := old(reveal P; c.x);
}

method False()
  ensures false
{
  var c := new C;
  c.x := 0;
  label L:
  c.x := 1;
  Old@L(c);
}
