// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/796: an attribute with a literal argument, such as {:weight 3}, on a
// quantifier inside a comprehension or lambda made Boogie exchange the variables that it captures. In each method a is
// 0 and b is 1, and both are used after the quantifier. The false assertions used to verify, and the true ones to fail.
// B3 uses its own axioms for lambdas and gives the same report.

function f(x: int): int { 5 }

predicate p(x: int) { x == 5 }

method ForallInSet(a: int, b: int)
  requires a == 0 && b == 1
{
  var s := iset x: int | (forall w {:weight 3} {:trigger f(w)} :: f(w) > x) && a <= x && x <= b;
  assert f(0) == 5;
  if * {
    assert 0 in s;
  } else {
    assert 0 !in s; // error
  }
}

// The control: without the literal the captures were always right.
method NoLiteral(a: int, b: int)
  requires a == 0 && b == 1
{
  var s := iset x: int | (forall w {:trigger f(w)} :: f(w) > x) && a <= x && x <= b;
  assert f(0) == 5;
  if * {
    assert 0 in s;
  } else {
    assert 0 !in s; // error
  }
}

method ExistsInSet(a: int, b: int)
  requires a == 0 && b == 1
{
  var s := iset x: int | (exists w {:weight 3} {:trigger p(w)} :: p(w) && w > x) && a <= x && x <= b;
  assert p(5);
  if * {
    assert 0 in s;
  } else {
    assert 0 !in s; // error
  }
}

method ForallInMap(a: int, b: int)
  requires a == 0 && b == 1
{
  var m := imap x: int | 0 <= x :: (forall w {:weight 3} {:trigger f(w)} :: f(w) > x) && a <= x && x <= b;
  assert f(0) == 5;
  assert !m[0]; // error
}

method ForallInLambda(a: int, b: int)
  requires a == 0 && b == 1
{
  var g := (x: int) => (forall w {:weight 3} {:trigger f(w)} :: f(w) > x) && a <= x && x <= b;
  assert f(0) == 5;
  assert !g(0); // error
}

method Nested(a: int, b: int)
  requires a == 0 && b == 1
{
  var s := iset x: int |
    (forall w {:weight 3} {:trigger f(w)} :: f(w) > x && (exists v {:weight 7} {:trigger p(v)} :: p(v) && v > x)) &&
    a <= x && x <= b;
  assert f(0) == 5 && p(5);
  if * {
    assert 0 in s;
  } else {
    assert 0 !in s; // error
  }
}
