// Lambdas capture the values of locals; a later assignment does not change them.
method CaptureTrue() {
  var y := 1;
  var f := x => x + y;
  y := 5;
  assert f(1) == 2;
}

method CaptureFalse() {
  var y := 1;
  var f := x => x + y;
  y := 5;
  assert f(1) == 6;
}

method HigherOrderTrue(g: int -> int)
  requires forall x :: g(x) > x
{
  var h := x => g(g(x));
  assert h(0) > 1;
}

method HigherOrderFalse(g: int -> int)
  requires forall x :: g(x) > x
{
  var h := x => g(g(x));
  assert h(0) > 2;
}
