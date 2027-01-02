// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// There are finitely many allocated references, but infinitely many allocated sequences. In an extreme lemma, an
// existential quantifier over infinitely many values must not be replaced by one over a prefix predicate.

greatest predicate H[nat](n: int) { n > 0 && H(n - 1) }

lemma NotH(n: nat)
  ensures !H(n)
{
  if n > 0 { NotH(n - 1); }
}

lemma PrefixH(k: nat, n: int)
  requires n >= k
  ensures H#[k](n)
{
  if k > 0 { PrefixH(k - 1, n - 1); }
}

greatest lemma L[nat]()
  ensures exists s: seq<object?> | allocated(s) :: H(|s|)
{
  var s: seq<object?> := seq(_k, _ => null);
  PrefixH(_k, |s|);
  assert allocated(s);
}

lemma False()
  ensures false
{
  L();
  var s: seq<object?> :| allocated(s) && H(|s|);
  NotH(|s|);
}
