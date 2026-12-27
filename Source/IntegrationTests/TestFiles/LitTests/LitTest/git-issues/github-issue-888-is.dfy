// RUN: %exits-with 2 %verify --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A type test cannot compare type arguments at run time.

datatype Option<+T> = None | Some(value: T)
type SmallNats = s: set<nat> | |s| < 3
newtype Wrapped<T(==)> = s: set<T> | |s| < 10 witness {}

method M(o: Option<int>, s: set<int>, q: seq<Option<int>>, n: Option<nat>, t: set<nat>) returns (r: bool) {
  r := o is Option<nat>; // error
  r := s is set<nat>; // error
  r := q is seq<Option<nat>>; // error
  r := s is SmallNats; // error
  r := s is Wrapped<nat>; // error

  // these can be tested
  r := n is Option<int>;
  r := t is set<int>;
  r := t is SmallNats;
  r := t is Wrapped<nat>;
  r := s is Wrapped<int>;

  // in ghost code, everything can be tested
  ghost var g := o is Option<nat>;
  assert s is set<nat> ==> forall x <- s :: 0 <= x;
}

// The same holds for a bound variable whose type is a newtype with type arguments
method Elements(w: set<Wrapped<int>>) returns (r: bool) {
  r := exists x: Wrapped<nat> :: x in w; // error
  r := exists x: Wrapped<int> :: x in w;
}
