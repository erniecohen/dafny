// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --resource-limit 2000000 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --legacy-b3-axiom-selection "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/792: a quantifier's {:weight} limits how deep the solver instantiates it.
// B3 dropped it. Dafny gives weight 3 to the axiom that unrolls a call at a literal argument. Both backends give the
// same report, within the resource limit.

predicate IsEven(n: int)
  requires 0 <= n
  ensures IsEven(n) ==> n == (n / 2) + (n / 2)
{
  (n / 2) * 2 == n
}

// Two recursive calls, and an argument that a branch equates with a literal: without the weight, the literal axiom is
// instantiated at every depth, and the search ends only at the limit.
function Pow2(n: int): int
  requires 0 <= n
  ensures 0 <= Pow2(n)
{
  if n == 0 then 1
  else if IsEven(n) then Pow2(n / 2) * Pow2(n / 2)
  else 2 * Pow2(n - 1)
}

function Pow2Control(n: int): int
  requires 0 <= n
  ensures 1 < Pow2Control(n) // fails
{
  if n == 0 then 1
  else if IsEven(n) then Pow2Control(n / 2) * Pow2Control(n / 2)
  else 2 * Pow2Control(n - 1)
}

lemma Pow2Vacuity(n: int)
  requires 0 <= n
{
  assert 0 <= Pow2(n);
  assert false; // fails
}

// The weight still lets a literal call be unrolled.
method Literal() {
  assert Pow2(3) == 8;
}

method LiteralControl() {
  assert Pow2(3) == 9; // fails
}

// A weight in the program. At 100 the solver does not use the quantifier, at 3 it does. The assertions follow from an
// instance by arithmetic: the solver makes an instance that contradicts the goal by itself at any weight.
function F(x: int): int
function G(x: int): int
predicate P(x: int)
function Q(x: int, y: int): int

method Default()
  requires forall x {:trigger F(x)} :: F(x) > x
{
  assert F(1) >= 1;
}

method Light()
  requires forall x {:weight 3} {:trigger F(x)} :: F(x) > x
{
  assert F(1) >= 1;
}

method LightControl()
  requires forall x {:weight 3} {:trigger F(x)} :: F(x) > x
{
  assert F(1) >= 3; // fails
}

method LightVacuity()
  requires forall x {:weight 3} {:trigger F(x)} :: F(x) > x
{
  assert F(1) >= 1;
  assert false; // fails
}

method Heavy()
  requires forall x {:weight 100} {:trigger F(x)} :: F(x) > x
{
  assert F(1) >= 1; // fails
}

method HeavyElsewhere()
  requires forall x {:trigger F(x)} :: F(x) > x
  requires forall x {:weight 100} {:trigger G(x)} :: G(x) > x
{
  assert F(1) >= 1;
}

method HeavyInside()
  requires P(1)
  requires forall x {:trigger P(x)} :: P(x) ==> F(x) > x && forall y {:weight 100} {:trigger Q(x, y)} :: Q(x, y) > y
{
  assert F(1) >= 1;
  assert Q(1, 2) >= 2; // fails
}
