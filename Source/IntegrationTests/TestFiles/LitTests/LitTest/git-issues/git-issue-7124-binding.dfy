// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --lemma-bindings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=datatype --general-newtypes --lemma-bindings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// Like git-issue-7124.dfy, for a lemma whose result is bound in an expression

type Pos = x: int | x > 0 witness 1
type Full<!T(!new)> = s: iset<T> | forall y: T :: y in s witness *

ghost predicate IsPos(y: int) { y > 0 }

lemma Missing<T(!new)>(s: Full<T>, b: bool := exists y: T :: y !in s) returns (r: bool)
  ensures r == b
{
  r := b;
}

lemma Positives() returns (si: iset<int>, s: Full<Pos>)
  ensures s == si && 0 !in si
{
  si := iset y: int | IsPos(y);
  s := si;
}

ghost function Bind(s: Full<Pos>): bool {
  var r := Missing(s);
  r
}

method Test() {
  ghost var si, s := Positives();
  ghost var t: Full<Pos> := s;
  assert !(var r := Missing(t); r);
  assert false; // error
}
