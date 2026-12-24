// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --general-newtypes --type-system-refresh --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --general-newtypes --type-system-refresh --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries --verification-time-limit:30 --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%S/Inputs/git-issue-747-stdlib.dfy" > "%t"
// RUN: %diff "%s.stdlib.expect" "%t"

function F(s: set<int>): bool requires s != {} { var p := var e :| e in s; true; p }

method NestedLetNegative(s: set<int>)
  requires s != {}
{
  assert !F(s);
}

method NestedLetVacuity(s: set<int>)
  requires s != {}
{
  assert F(s);
  assert false;
}

newtype Bool = bool

newtype BoolBool = b: Bool | true {
  function G(): int {
    if this then
      var b: Bool := this as Bool;
      var bb := b as bool;
      if bb then 9 else -1
    else
      8
  }
}

method NewtypePositive(b: BoolBool) {
  assert b ==> b.G() == 9;
}

method NewtypeNegative(b: BoolBool) {
  assert b ==> b.G() == 8;
}

method NewtypeVacuity(b: BoolBool) {
  assert b ==> b.G() == 9;
  assert false;
}

// A let nested in a let's right-hand side, in a function body and in a method body.

function NestedLet(y: int): int
  requires y != 0
{
  var m := var x := y; x;
  10 / m
}

method NestedLetFunctionPositive(y: int)
  requires y != 0
{
  assert NestedLet(y) == 10 / y;
}

method NestedLetFunctionNegative(y: int)
  requires y != 0
{
  assert NestedLet(y) == 10 / y + 1;
}

method NestedLetMethodPositive(y: int)
  requires y != 0
{
  var m := var u := var x := y; x; u;
  assert 10 / m == 10 / y;
}

method NestedLetMethodNegative(y: int)
  requires y != 0
{
  var m := var u := var x := y; x + 1; u;
  assert m == y;
}

method NestedLetMethodVacuity(y: int)
  requires y != 0
{
  var m := var u := var x := y; x; u;
  assert 10 / m == NestedLet(y);
  assert false;
}

// Chained datatype updates, in a function body, its postcondition, and a method's postcondition.

datatype Interval = Interval(lo: int, hi: int)

function Shift(x: Interval, d: int): Interval
  ensures Shift(x, d).hi == x.hi + d
{
  x.(lo := x.lo + d).(hi := x.hi + d)
}

function ShiftNegative(x: Interval, d: int): Interval
  ensures ShiftNegative(x, d).hi == x.hi
{
  x.(lo := x.lo + d).(hi := x.hi + d)
}

method ShiftMethodPositive(x: Interval, d: int) returns (r: Interval)
  ensures r == x.(lo := x.lo + d).(hi := x.hi + d)
{
  r := Interval(x.lo + d, x.hi + d);
}

method ShiftMethodNegative(x: Interval, d: int) returns (r: Interval)
  ensures r == x.(lo := x.lo + d).(hi := x.hi + d)
{
  r := Interval(x.lo + d, x.hi);
}

method ShiftVacuity(x: Interval, d: int)
{
  assert x.(lo := x.lo + d).(hi := x.hi + d) == Shift(x, d);
  assert false;
}

// A quantifier with a well-formedness check in a let's right-hand side. Without the precondition, the division by
// zero is reported.

function QuantifierLet(z: int): int
  requires z != 0
{
  var b := forall c: int {:nowarn} :: (5 / z == c);
  40 / z
}

function QuantifierLetNegative(z: int): int {
  var b := forall c: int {:nowarn} :: (5 / z == c);
  40
}

// A let whose right-hand side reads a variable that is bound to a quantifier.

predicate P(c: int)

ghost function QuantifierReadByALet(z: int): bool
  requires z != 0
{
  var b := forall c: int :: 5 / z == 5 / z && P(c);
  var d := b && b;
  d
}

method QuantifierPositive(z: int)
  requires z != 0 && QuantifierReadByALet(z)
{
  assert QuantifierLet(z) == 40 / z;
  assert P(3);
}

method QuantifierNegative(z: int)
  requires z != 0
{
  assert QuantifierReadByALet(z);
}

method QuantifierVacuity(z: int)
  requires z != 0 && QuantifierReadByALet(z)
{
  assert P(QuantifierLet(z));
  assert false;
}
