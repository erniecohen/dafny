// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify --additional-axioms=true --solver-path "%review-z3-4.12.1" --type-system-refresh --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// As github-issue-1067-constraint.dfy, for newtypes. Lines marked "error" fail with and without --additional-axioms; lines
// marked "option" fail only without it.

predicate Holds(b: bool) { b }
newtype True = b: bool | Holds(b) witness true
predicate Small(b: bv8) { b < 10 }
newtype SmallBits = b: bv8 | Small(b)
ghost predicate Five<A(!new)>(x: int) { x == 5 && exists a: A :: true }
newtype G<A(!new)> = x: int | Five<A>(x) witness *

method Newtypes<A(!new)>(t: True, s: SmallBits, g: G<A>, h: G<bool>) {
  assert t as bool; // option
  assert s as bv8 < 10; // option
  assert g as int == 5; // option
  assert h as int == 5; // option
}

method Vacuity<A(!new)>(t: True, s: SmallBits, g: G<A>, h: G<bool>) {
  assert Holds(t as bool) && Small(s as bv8) && Five<A>(g as int) && Five<bool>(h as int);
  assert false; // error
}

ghost predicate Six<A(!new)>(x: int) requires exists a: A :: true { x == 6 }
newtype IfInhabited<A(!new)> = x: int | (exists a: A :: true) ==> Six<A>(x) witness *
newtype IllFormed<A(!new)> = x: int | Six<A>(x) witness * // error: precondition

method PartialVacuity(i: IfInhabited<bool>) {
  assert false; // error
}
