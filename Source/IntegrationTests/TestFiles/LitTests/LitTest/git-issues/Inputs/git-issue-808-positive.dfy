// Calculations with "<==" steps whose lines are well-formed verify under the new order of the checks and
// the old one (https://github.com/erniecohen/dafny/issues/808).
function G(n: nat): int
  requires n < 100
{ 1 }

method EndsInTrue() {
  calc { G(2) > 0; == true; }
}

method Reverse(x: int) {
  calc { x > 1; <== x > 2; <== x > 3; <==> 3 < x; }
}

method MixedReverse(x: int) {
  calc { x > 1; <==> 1 < x; <== x > 2; <== x > 3; <==> 3 < x; }
  assert x > 3 ==> x > 1;
}

// The well-formedness of a line may depend on the line itself
method Guarded(x: int) {
  calc { 0 <= x < 100 && G(x) > 0; <== 0 <= x < 50 && G(x) > 0; <== x == 3; }
}

method Forward(x: int) {
  calc { x > 3; ==> x > 2; ==> x > 1; }
  calc { x + 1; == 1 + x; < 2 + x; }
}

opaque predicate Small(n: nat) { n < 100 }

method Hint(n: nat)
  requires Small(n)
{
  calc { n == n; == { reveal Small(); } G(n) > 0; == true; }
}
