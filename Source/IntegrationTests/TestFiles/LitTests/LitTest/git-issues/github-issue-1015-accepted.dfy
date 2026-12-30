// RUN: %verify --allow-warnings "%s" > "%t"
// RUN: %verify --allow-warnings --type-system-refresh --general-traits=datatype --general-newtypes "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Positive control for https://github.com/erniecohen/dafny/issues/1015: a constraint or a witness may instantiate a
// generic declaration with any type that does not depend on the constrained type, and other declarations may
// instantiate one with the constrained type.

function Id<X>(x: X): X { x }
ghost predicate Any<X(!new)>() { exists x: X :: Id(x) == x }
lemma NonEmpty<X(00, !new)>()
  ensures Any<X>()
{ var x: X :| true; assert Id(x) == x; }

type Small = x: int | 0 <= x < 10 witness 3

// The constraint and the witness use an earlier subset type as a type argument.
type S = x: int | P(x) ghost witness W()
ghost predicate P(x: int) { Any<Small>() && x > 5 }
ghost function W(): int
  ensures P(W())
{ NonEmpty<Small>(); 6 }

// The type arguments of a generic type, and of its uses.
type Pair<X(!new)> = p: (X, X) | Same<X>(p.0, p.1) witness *
ghost predicate Same<X(!new)>(x: X, y: X) { Id(x) == Id(y) && Any<X>() }
newtype N = x: int | Q(x) witness 6
predicate Q(x: int) { Id<int>(x) > 5 }
function Two(n: N): Pair<N>
  requires Any<N>()
{ (n, n) }

// Uses of S after its definition.
lemma Uses(s: S)
  ensures Any<S>() && P(s) && s > 5
{ NonEmpty<S>(); assert Id(s) == s; }

// A recursive function over the values of a subset type.
function Sum(xs: seq<Small>): int {
  if xs == [] then 0 else Id<Small>(xs[0]) + Sum(Id<seq<Small>>(xs[1..]))
}

// An iterator may use its own type, written or inferred, as a class may.
iterator Self() yields (y: int)
{
  ghost var written: set<Self> := {this};
  ghost var inferred := Id(this);
  assert inferred in written;
}
