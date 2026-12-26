// RUN: %exits-with 4 %verify --iterator-body-triggers "%s" > "%t"
// RUN: %exits-with 4 %verify --iterator-body-triggers --type-system-refresh "%s" >> "%t"
// RUN: %exits-with 4 %verify "%s" >> "%t"
// RUN: %exits-with 2 %verify --iterator-body-triggers --show-hints "%S/Inputs/github-issue-887-hints.dfy" >> "%t"
// RUN: %exits-with 0 %verify --show-hints "%S/Inputs/github-issue-887-hints.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/887): with --iterator-body-triggers, forall statements and
// quantifiers in the body of an iterator are prepared for the verifier like those in the body of a method.

// ----- each iterator verifies with the option, as the method next to it does

iterator Assign(a: array<int>) yields (x: int)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length { a[i] := i; }
  assert a[2] == 2; // error without the option
  forall i | 0 <= i < a.Length - 1 { a[i + 1] := 7; }
  assert a[3] == 7; // error without the option
}

method AssignInMethod(a: array<int>)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length { a[i] := i; }
  assert a[2] == 2;
  forall i | 0 <= i < a.Length - 1 { a[i + 1] := 7; }
  assert a[3] == 7;
}

ghost function F(i: int): int
lemma Fact(i: int) ensures {:axiom} F(i) == 3

iterator Call() yields (x: int)
{
  forall i { Fact(i); }
  assert F(5) == 3;
  yield 3;
  forall i ensures F(i) == 3 { Fact(i); }
  assert F(6) == 3;
}

predicate P(i: int)
predicate Q(i: int)

iterator Quantifiers(s: seq<int>) yields (x: int)
  requires forall i :: P(i) && Q(i)
{
  assert forall i :: P(i) && Q(i);
  assert P(3);
  var t := set i | 0 <= i < |s| && s[i] > 0 :: s[i];
  var y: int :| P(y);
  assert Q(y);
  yield y;
}

// ----- wrong assertions are still rejected

iterator WrongAssign(a: array<int>) yields (x: int)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length { a[i] := i; }
  assert a[2] == 3; // error
}

iterator Partial(a: array<int>) yields (x: int)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length - 1 { a[i + 1] := 7; }
  assert a[0] == 7; // error: a[0] is not assigned
}

iterator Vacuity(a: array<int>) yields (x: int)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length { a[i] := i; }
  yield 3;
  assert false; // error
}

iterator AfterYield(a: array<int>) yields (x: int)
  modifies a
  requires a.Length > 5
{
  forall i | 0 <= i < a.Length { a[i] := i; }
  yield 3;
  assert a[2] == 2; // error: the caller may have changed the array
}

iterator WrongQuantifier() yields (x: int)
  requires forall i :: P(i)
{
  assert forall i :: P(i) && Q(i); // error
}

iterator NoBody(a: array<int>) yields (x: int)
  requires forall i :: P(i) && Q(i)
