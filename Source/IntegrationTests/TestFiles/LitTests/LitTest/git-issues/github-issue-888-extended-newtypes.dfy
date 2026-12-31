// RUN: %exits-with 2 %verify --type-system-refresh --general-newtypes --extended-newtype-bases "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A type test between newtypes over the same base type cannot compare their type arguments at run time.

datatype Option<T> = None | Some(value: T)
newtype Optional<T> = Option<T>
newtype Present<T> = o: Optional<T> | true

method M(o: Option<int>, p: Optional<int>, q: Present<int>, n: Optional<nat>) returns (r: bool) {
  r := o is Optional<nat>; // error
  r := p is Option<nat>; // error
  r := p is Optional<nat>; // error
  r := p is Present<nat>; // error
  r := q is Optional<nat>; // error

  // these can be tested
  r := o is Optional<int>;
  r := p is Option<int>;
  r := p is Present<int>;
  r := q is Optional<int>;
  r := n is Present<nat>;

  // in ghost code, everything can be tested
  ghost var g := p is Present<nat>;
}
