// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-warnings --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-warnings --legacy-rewritten-quantifier-can-calls "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/847): trigger selection names a term of a quantifier, so
// "forall j :: 0 < j ==> F(j) <= F(j + F(j))" becomes "forall j, t | t == j + F(j) :: ...", and the fact that says which
// calls in it are allowed then had "F(j)" outside the guard "0 < j".  The postcondition of F at 0 is false, so
// this fact is false, but whether the solver sees that depends on the terms it has.  So the verdicts here are the
// same with --legacy-rewritten-quantifier-can-calls; RewrittenQuantifierCanCallTests checks the facts, and proves
// false from the legacy one.  Here each line marked "error" must be reported, and the rest must be proved.

function F(i: int): int
  requires 0 < i
  ensures 0 < F(i) <= i
{ i }

predicate P(i: int) { true }
predicate Zero(i: int) { i == 0 }
function H(i: int): int { i }

// The term is named in a precondition, a function body, an assertion, an exists, a forall statement.

lemma Precondition(n: int, i: int)
  requires forall j :: 0 < j < i && i <= j + F(j) <= n ==> F(j) <= F(j + F(j))
  ensures false // error
{ }

ghost predicate Body(n: int) {
  forall j :: 0 < j < n ==> F(j) <= F(j + F(j))
}

lemma UseBody(n: int)
  requires Body(n)
  ensures false // error
{ }

lemma Exists(n: int)
  requires !exists j :: 0 < j < n && F(j) > F(j + F(j))
  ensures false // error
{ }

lemma Statement(n: int)
  ensures false // error
{
  forall j | 0 < j < n ensures F(j) <= F(j + F(j)) { }
}

// H(i) would loop in the second part, so the parts get different triggers, and the third part is merged into the first
// one, ahead of its guard.

lemma Merged(z: int)
  requires Zero(z)
  requires !forall i {:matchinglooprewrite false} :: P(i) && (if H(i) <= H(i + 1) then 0 < i else false) && 0 < F(i + i)
  ensures false // error
{
  assert P(z);
}

lemma MergedExists(z: int)
  requires Zero(z)
  requires exists i {:matchinglooprewrite false} :: !P(i) || (if H(i) <= H(i + 1) then !(0 < i) else true) || F(i + i) <= 0
  ensures false // error
{
  assert P(z);
}

// Positive controls: the guard holds, so the calls are allowed.

lemma Good(n: int)
  requires forall j :: 0 < j < n ==> F(j) <= F(j + F(j)) - j
  requires 3 < n
  ensures F(3) <= F(3 + F(3)) - 3
{ }

lemma GoodPostcondition(n: int)
  ensures forall j :: 0 < j < n ==> F(j) <= F(j + F(j))
{ }

lemma GoodExists(n: int)
  requires exists j :: 0 < j < n && F(j) <= F(j + F(j))
  ensures 1 < n
{ }

lemma GoodBody(n: int)
  ensures Body(n)
{ }

lemma GoodStatement(n: int, k: int)
  requires 0 < k < n
  ensures F(k) <= F(k + F(k))
{
  forall j | 0 < j < n ensures F(j) <= F(j + F(j)) { }
}

lemma GoodMerged(k: int)
  requires forall i {:matchinglooprewrite false} | 0 < i :: P(i) && H(i) <= H(i + 1) && 0 < F(i + i) + k
  ensures 0 < F(6) + k
{
  assert P(3) && F(3 + 3) > 0;
}
