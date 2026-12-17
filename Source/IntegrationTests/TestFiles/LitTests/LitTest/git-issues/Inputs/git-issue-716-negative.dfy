include "../git-issue-716.dfy"

lemma Vacuity(f: int -> int, g: int -> int)
  requires forall x :: f(x) == g(x)
{
  Extensionality(f, g);
  assert f == g;
  assert false;
}

lemma Distinct() {
  var f := (x: int) => x;
  var g := (x: int) => x + 1;
  assert f == g;
}
