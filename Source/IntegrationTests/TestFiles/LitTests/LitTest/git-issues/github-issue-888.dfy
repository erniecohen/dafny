// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// There is no way to check at run time that a set<int> is a set<nat>, or that an Option<int> is an Option<nat>. So, a compiled
// type test or comprehension that depends on this must be rejected, regardless of whether the constraint is ghost.

ghost predicate G(x: int) { x != 1 }
type S = x: int | G(x) witness 0
datatype Option<+T> = None | Some(value: T)
type Evens = s: set<nat> | |s| % 2 == 0
type Gs = s: set<int> | |s| < 3 && forall x <- s :: G(x) witness {}
trait Tr<T> { }
class Cl<T> extends Tr<T> { }

// The bound variable is equal to a value of another type
method Exact(s: set<int>, q: seq<int>, m: map<int, int>, b: multiset<int>, o: Option<int>, f: int ~> int) returns (r: bool) {
  r := exists x: set<nat> :: x == s; // error
  r := exists x: seq<S> :: x == q; // error
  r := exists x: map<nat, int> :: x == m; // error
  r := exists x: map<int, nat> :: m == x; // error
  r := exists x: multiset<nat> :: x == b; // error
  r := exists x: Option<nat> :: x == o; // error
  r := forall x: Option<S> :: x == o ==> x.None?; // error
  r := exists x: Evens :: x == s; // error
  r := exists x: Gs :: x == s; // error
  r := exists x: seq<Option<nat>> :: x == [o]; // error
}

// The bound variable is a subset of a set of another type
method Subsets(s: set<int>) returns (r: bool, u: set<set<nat>>) {
  r := forall x: set<S> | x <= s :: |x| < 10; // error
  r := exists x: set<nat> | x <= s :: |x| == 3; // error
  u := set x: set<nat> | x <= s; // error
  r := exists x: Evens | x <= s :: |x| == 2; // error
}

// The values of the bound variable come from a collection of values of another type
method Collections(s: set<set<int>>, q: seq<seq<int>>, b: multiset<Option<int>>, m: map<seq<int>, bool>)
  returns (r: bool, u: set<nat>, n: map<seq<nat>, int>)
{
  r := exists x: set<nat> :: x in s; // error
  r := forall x: seq<S> | x in q :: x == []; // error
  r := exists x: Option<nat> :: x in b; // error
  r := exists x: seq<nat> :: x in m; // error
  r := exists x: seq<nat> :: x in m.Keys; // error
  r := exists x: Evens :: x in s; // error
  u := set x: set<nat> | x in s :: |x|; // error
  n := map x: seq<nat> | x in q :: |x|; // error
  n := map x: seq<nat> | x in m :: |x|; // error
}

// Members of classes and traits, and iterators
class Member {
  method M(s: set<set<int>>) returns (r: bool) {
    r := exists x: set<S> :: x in s; // error
  }
  function F(s: set<int>): bool {
    exists x: set<nat> :: x == s // error
  }
}
trait TraitMember {
  method M(s: set<set<int>>) returns (r: bool) {
    r := exists x: set<S> :: x in s; // error
  }
}
iterator Iter(s: set<set<int>>) yields (r: bool) {
  r := exists x: set<S> :: x in s; // error
}

// Forall statements
method ForallStatement(q: seq<seq<int>>, a: array<int>) modifies a {
  forall x: seq<nat> | x in q && |x| == 1 && x[0] < a.Length { // error
    a[x[0]] := 0;
  }
}

// Type arguments of generic classes
method Generic(c: set<Tr<int>>) returns (r: bool) {
  r := exists x: Cl<int> :: x in c; // this can be tested
}

// A constraint of the bound variable's own type that is ghost
method OwnConstraint(s: set<int>, i: int) returns (r: bool) {
  r := exists x: S :: x in s; // error
  r := exists x: S :: x == i; // error
  r := exists x: S :: 0 <= x < 10; // error
}
class OwnConstraintInClass {
  method M(s: set<int>, i: int) returns (r: bool) {
    r := exists x: S :: x in s; // error
    r := exists x: S :: x == i; // error
    r := exists x: S :: 0 <= x < 10; // error
  }
}
iterator OwnConstraintInIterator(s: set<int>, i: int) yields (r: bool) {
  r := exists x: S :: x in s; // error
  r := exists x: S :: x == i; // error
  r := exists x: S :: 0 <= x < 10; // error
}

// In ghost code, all of these are allowed
method Ghost(s: set<int>, t: set<set<int>>) {
  ghost var r := exists x: set<nat> :: x == s;
  r := forall x: set<S> | x <= s :: |x| < 10;
  r := exists x: set<nat> :: x in t;
  assert forall x: set<nat> | x in t :: x <= x;
}

// From "object", the type arguments of a generic class cannot be known
class Cell<T> { }
method Object(o: object, c: Cell<nat>) returns (r: bool) {
  r := exists x: Cell<nat> :: x == o; // error
  r := exists x: Cell<nat> :: x == c; // nothing to test
}
