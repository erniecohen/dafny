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
