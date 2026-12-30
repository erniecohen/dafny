// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --type-system-refresh:false --general-traits:legacy --general-newtypes:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --legacy-b3-axiom-selection "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/788: a call with literal arguments is unrolled without spending
// fuel, by an axiom whose trigger holds the literal marker. B3 erased the marker and then dropped the axiom.
// Both backends give the same report.

function Fib(n: nat): nat { if n < 2 then n else Fib(n - 1) + Fib(n - 2) }

method Literal() {
  assert Fib(3) == 2;
  assert Fib(4) == 3;
  assert Fib(5) == 5;
}

method LiteralControl3() {
  assert Fib(3) == 3; // fails
}

method LiteralControl5() {
  assert Fib(5) == 6; // fails
}

method LiteralVacuity() {
  assert Fib(5) == 5;
  assert false; // fails
}

// A call at another argument is unrolled once per unit of fuel, also next to a literal call. If the literal axiom
// applied to it, at least four unrollings would prove the first bound, and nothing would bound them.
method NonLiteral(n: nat)
  requires n >= 20
{
  assert Fib(4) == 3;
  assert Fib(n) == Fib(n - 1) + Fib(n - 2);
  assert Fib(n) >= 5; // fails
}

method NonLiteralVacuity(n: nat)
  requires n >= 20
{
  assert Fib(n) == Fib(n - 1) + Fib(n - 2);
  assert false; // fails
}

// The literal call occurs only in the definition of another function.
function Shifted(n: nat): nat { n + Fib(5) }

method Nested(n: nat) {
  assert Shifted(n) == n + 5;
}

method NestedControl(n: nat) {
  assert Shifted(n) == n + 6; // fails
}

// Literals of other types: a sequence, a datatype value, a Boolean, and a value of a type parameter.
function Length(s: seq<int>): nat { if s == [] then 0 else 1 + Length(s[1..]) }

datatype List = Nil | Cons(head: int, tail: List)
function Sum(l: List): int { match l case Nil => 0 case Cons(h, t) => h + Sum(t) }

function Alternate(b: bool, n: nat): bool decreases n { if n == 0 then b else !Alternate(!b, n - 1) }

function Repeat<T>(x: T, n: nat): seq<T> { if n == 0 then [] else [x] + Repeat(x, n - 1) }

method OtherTypes() {
  assert Length([1, 2, 3, 4]) == 4;
  assert Sum(Cons(1, Cons(2, Cons(3, Cons(4, Nil))))) == 10;
  assert Alternate(false, 5) == false;
  assert |Repeat(true, 4)| == 4;
}

method SequenceControl() {
  assert Length([1, 2, 3, 4]) == 5; // fails
}

method DatatypeControl() {
  assert Sum(Cons(1, Cons(2, Cons(3, Cons(4, Nil))))) == 11; // fails
}

// Hiding the function hides the literal axiom too.
method Revealed() {
  hide *;
  reveal Fib;
  assert Fib(5) == 5;
}

method Hidden() {
  hide *;
  assert Fib(5) == 5; // fails
}

method RevealedNonLiteral(n: nat)
  requires n >= 20
{
  hide *;
  reveal Fib;
  assert Fib(n) >= 5; // fails
}
