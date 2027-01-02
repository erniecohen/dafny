// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// A decreases clause is not allowed to use what depends on the termination that it is there to prove

function F(x: nat): nat
  ensures false
{
  L(x);
  0
}

lemma L(x: nat)
  ensures false
  decreases F(x) // error: mutually recursive
{
  var _ := F(x);
}

function G(x: nat): nat
  ensures false
{
  Value(x);
  0
}

lemma Value(x: nat)
  ensures false
  decreases var g := G; g(x) // error: mutually recursive
{
  var _ := G(x);
}

twostate function TF(x: nat): nat
  ensures false
{
  TL(x);
  0
}

twostate lemma TL(x: nat)
  ensures false
  decreases TF(x) // error: mutually recursive
{
  var _ := TF(x);
}

lemma Self(x: nat)
  decreases assert true by { Self(x); } x // error: calls itself
{
}

function Statement(x: nat): nat
  decreases assert true by { Calls(x); } x // error: mutually recursive
{
  0
}

lemma Calls(x: nat) {
  var _ := Statement(x);
}

greatest predicate P(x: int) { P(x) }

function H(x: int): int {
  E(x);
  0
}

greatest lemma E(x: int)
  decreases H(x) // error: mutually recursive
  ensures P(x)
{
  E(x);
}

function Helper(x: nat): nat { x }

lemma HelperLemma(x: nat)
  ensures Helper(x) == x
{
}

lemma Valid(x: nat)
  decreases (HelperLemma(x); var h := Helper; Helper(x) + h(x))
{
  if x > 0 {
    Valid(x - 1);
  }
}

method ByMethodCaller(x: nat) {
  var _ := ByMethod(x);
}

function ByMethod(x: nat): nat
  decreases Helper(x)
{
  0
} by method {
  return 0;
}
