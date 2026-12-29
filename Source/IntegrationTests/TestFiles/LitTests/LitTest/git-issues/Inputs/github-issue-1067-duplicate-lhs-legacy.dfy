// The old rule accepts these statements. The first left-hand side is assigned last, in the proof as in compiled code.

datatype Result = Failure | Success(value: int) {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result requires Failure? { this }
  function Extract(): int requires Success? { value }
}

method MR() returns (r: Result, y: int)
  ensures r == Success(1) && y == 2
{
  return Success(1), 2;
}

method CallInMatch(n: int) returns (r: Result)
  ensures n == 0 ==> r == Success(1)
{
  var x := 0;
  match n {
    case 0 =>
      x, x :- MR();
    case _ =>
  }
  return Success(x);
}

method Update(a: Result) returns (r: Result)
  ensures r == a
{
  var x;
  x, x :- a, 2;
  return Success(x);
}

method UpdateInMatch(a: Result) returns (r: Result)
  ensures a == Success(3) ==> r == a
{
  var x := 0;
  match a {
    case Success(3) =>
      x, x :- a, 2;
    case _ =>
  }
  return Success(x);
}

method Main() {
  var r := CallInMatch(0);
  var s := Update(Success(5));
  var t := UpdateInMatch(Success(3));
  assert r == Success(1) && s == Success(5) && t == Success(3);
  print r, " ", s, " ", t, "\n";
}
