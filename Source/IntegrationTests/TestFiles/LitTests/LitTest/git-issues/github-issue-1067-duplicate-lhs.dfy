// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %verify --legacy-unchecked-duplicate-lhs "%S/Inputs/github-issue-1067-duplicate-lhs-legacy.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The left-hand sides of an assignment must be distinct. For ":-" the first one was not compared with the others in
// a copy of the statement, such as the one in a case of a match statement, or if there was no method call.

datatype Result = Failure | Success(value: int) {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Result requires Failure? { this }
  function Extract(): int requires Success? { value }
}

class C {
  var f: int
}

method MR() returns (r: Result, y: int)
method MR3() returns (r: Result, y: int, z: int)

method Call() returns (r: Result) {
  var x;
  x, x :- MR(); // error: x and x
  return Success(x);
}

method CallInMatch(n: int) returns (r: Result) {
  var x := 0;
  match n {
    case 0 =>
      x, x :- MR(); // error: x and x
    case _ =>
  }
  return Success(x);
}

method Update(a: Result) returns (r: Result) {
  var x;
  x, x :- a, 2; // error: x and x
  return Success(x);
}

method UpdateInMatch(a: Result) returns (r: Result) {
  var x := 0;
  match a {
    case Success(3) =>
      x, x :- a, 2; // error: x and x
    case _ =>
  }
  return Success(x);
}

method LastOfThree(n: int) returns (r: Result) {
  var x, y := 0, 0;
  match n {
    case 0 =>
      x, y, x :- MR3(); // error: x and x
    case _ =>
  }
  return Success(x + y);
}

method NestedMatch(n: int, m: int) returns (r: Result) {
  var x := 0;
  match n {
    case 0 =>
      match m {
        case 1 =>
          for i := 0 to m
          {
            x, x :- MR(); // error: x and x
          }
        case _ =>
      }
    case _ =>
  }
  return Success(x);
}

method Fields(n: int, a: Result, c: C, d: C) returns (r: Result)
  modifies c, d
{
  match n {
    case 0 =>
      c.f, d.f :- a, 2; // error: c and d may be the same
    case _ =>
  }
  return a;
}

method Elements(n: int, a: array<int>, i: int, j: int) returns (r: Result)
  requires 0 <= i < a.Length && 0 <= j < a.Length
  modifies a
{
  match n {
    case 0 =>
      a[i], a[j] :- MR(); // error: i and j may be the same
    case _ =>
  }
  return Failure;
}

method Matrix(a: Result, m: array2<int>, i: int, j: int) returns (r: Result)
  requires 0 <= i < m.Length0 && 0 <= j < m.Length0 && 0 < m.Length1
  modifies m
{
  m[i, 0], m[j, 0] :- a, 2; // error: i and j may be the same
  return a;
}

// Distinct left-hand sides are accepted.

method Distinct(n: int, a: Result, c: C, d: C, e: array<int>, i: int, j: int) returns (r: Result)
  requires c != d
  requires 0 <= i < j < e.Length
  modifies c, d, e
  ensures r.Success? ==> n == 0 && a.Success? && r == a
{
  match n
  case 0 =>
    var x, y;
    x, y :- a, 2;
    assert x == a.value && y == 2;
    x, y :- MR();
    c.f, d.f :- a, 2;
    assert c.f == a.value && d.f == 2;
    c.f, d.f :- MR();
    e[i], e[j] :- a, 2;
    assert e[i] == a.value && e[j] == 2;
    e[i], e[j] :- MR();
    x, c.f, e[i] :- a, 2, 3;
    assert x == a.value && c.f == 2 && e[i] == 3;
    return a;
  case _ =>
    return Failure;
}

method DistinctWithoutMatch(a: Result, c: C, d: C) returns (r: Result)
  requires c != d
  modifies c, d
{
  c.f, d.f :- a, 2;
  assert c.f == a.value && d.f == 2;
  return a;
}
