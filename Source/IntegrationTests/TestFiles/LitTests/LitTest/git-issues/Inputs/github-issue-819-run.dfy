// Used by github-issue-819.dfy: a program that verifies under --legacy-unguarded-nullary-can-call although its
// assertion does not hold when it runs (https://github.com/erniecohen/dafny/issues/819).
predicate Q(x: int) { true }

function F(): int
  requires forall x: int :: Q(x)
  ensures F() == 1
{ 0 }

method Main() {
  var y := F();
  assert y == 1;
  print "y = ", y, "\n";
}
