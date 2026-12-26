// With the option, a variable that occurs only in the reads clause is not substituted, which proves false

class Object {}

ghost function K(n: nat, o: Object): set<Object> {
  if n == 0 then {} else {o}
}

lemma L(n: nat, o: Object)
  ensures ((x: int) reads K(n, o) => 0).reads(0) == K(n, o)
{
}

lemma Bad(o: Object)
  ensures false
{
  forall m: nat {
    L(m, o);
  }
  assert K(0, o) == {};
  assert K(1, o) == {o};
}
