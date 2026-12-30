// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --legacy-b3-axiom-selection "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/793: the well-formedness checks of each assertion below branch on
// constants. B3 took every path through all of them for each assertion, also through those after it, and no limit
// stopped it. Both backends give the same report, within the resource limit.

ghost predicate P(x: int, y: int)
ghost predicate Q(x: int)

method Test(z: int) {
  assume {:axiom} forall x: int, y: int :: P(x, y) == P(y, x);
  assume {:axiom} forall x: int, y: int :: P(x, y) == (P(y, x));
  assume {:axiom} forall x: int, y: int :: P(x, y) == P(x, y+1);
  assert forall x :: true || Q(x) || Q(0);
  assert forall x :: true || Q(x) || Q(z);
  assert forall x :: true || P(x, 1) || P(x, z);
  assert forall x :: true || Q(x) || Q(0+1);
  assert forall x :: true || Q(x) || Q(if z > 1 then z else 3 * z + 1);
  assert forall x :: true || Q(x) || Q(if z > 1 then x else 3 * z + 1);
  assert forall x :: true || Q(x) || (var xx := x+1; Q(xx));
}

method Control(z: int) {
  assert forall x :: true || Q(x) || Q(0);
  assert forall x :: true || Q(x) || Q(z);
  assert forall x :: true || P(x, 1) || P(x, z);
  assert Q(z); // fails
  assert forall x :: true || Q(x) || Q(0+1);
  assert forall x :: true || Q(x) || Q(if z > 1 then z else 3 * z + 1);
  assert forall x :: true || Q(x) || Q(if z > 1 then x else 3 * z + 1);
  assert forall x :: true || Q(x) || (var xx := x+1; Q(xx));
}

method Vacuity(z: int) {
  assert forall x :: true || Q(x) || Q(0);
  assert forall x :: true || Q(x) || Q(z);
  assert forall x :: true || P(x, 1) || P(x, z);
  assert forall x :: true || Q(x) || Q(0+1);
  assert forall x :: true || Q(x) || Q(if z > 1 then z else 3 * z + 1);
  assert forall x :: true || Q(x) || Q(if z > 1 then x else 3 * z + 1);
  assert forall x :: true || Q(x) || (var xx := x+1; Q(xx));
  assert false; // fails
}

// No path that a constant allows reaches the first assertion.
method Unreachable(z: int) {
  if true || z > 0 {
    return;
  }
  assert false;
}

method Reachable(z: int) {
  if false && z > 0 {
    return;
  }
  assert false; // fails
}
