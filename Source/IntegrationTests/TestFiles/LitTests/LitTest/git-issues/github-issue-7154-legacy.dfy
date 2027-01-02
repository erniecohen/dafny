// RUN: %testDafnyForEachResolver "%s" -- --legacy-heap-assumptions

// The old rules accept these programs, each of which is wrong

function F(x: nat): nat
  ensures false
{
  L(x);
  0
}

lemma L(x: nat)
  ensures false
  decreases F(x)
{
  var _ := F(x);
}
