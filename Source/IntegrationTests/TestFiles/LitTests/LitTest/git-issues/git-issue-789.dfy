// RUN: %exits-with 4 %verify --type-system-refresh --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --type-system-refresh --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/789: both backends give the same report.

// The facts about an array's initial elements are quantifiers triggered by a read of the heap, and the read
// is an {:inline} Boogie function. B3 used to leave the call in the trigger, where it matched nothing.
method Identity() {
  var a := new int[3](i => i);
  assert a[2] == 2;
}

method IdentityControl() {
  var a := new int[3](i => i);
  assert a[2] == 1; // fails: the element is 2
}

method Constant() {
  var a := new int[3](i => 7);
  assert a[0] == 7 && a[2] == 7;
}

method ConstantControl() {
  var a := new int[3](i => 7);
  assert a[0] == 8; // fails: the element is 7
}

method Parameter(f: int ~> int)
  requires forall i :: f.requires(i) && f(i) == i + 1
{
  var a := new int[3](f);
  assert a[2] == 3;
}

method ParameterControl(f: int ~> int)
  requires forall i :: f.requires(i) && f(i) == i + 1
{
  var a := new int[3](f);
  assert a[2] == 4; // fails: the element is 3
}

method ParameterApplied(f: nat -> int, n: nat)
  requires n > 4
{
  var a := new int[n](i requires 0 <= i => f(i));
  assert a[4] == f(4);
  assert forall i | 0 <= i < n :: a[i] == f(i);
}

method ParameterAppliedControl(f: nat -> int, n: nat)
  requires n > 4
{
  var a := new int[n](i requires 0 <= i => f(i));
  assert a[4] == f(3); // fails: f may differ at 3 and 4
}

method Matrix() {
  var m := new int[2, 3]((i, j) => 10 * i + j);
  assert m[1, 2] == 12;
}

// The facts are consistent.
method Vacuity(f: int ~> int)
  requires forall i :: f.requires(i) && f(i) == i + 1
{
  var a := new int[3](i => i);
  var b := new int[3](i => 7);
  var c := new int[3](f);
  assert a[2] == 2 && b[2] == 7 && c[2] == 3;
  assert false; // fails
}
