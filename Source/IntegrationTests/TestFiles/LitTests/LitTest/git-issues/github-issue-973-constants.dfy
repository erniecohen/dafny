// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-traits=full --general-newtypes=true

// The type descriptor of a newtype that extends a trait has the functions that convert to and from values of the trait
// (https://github.com/erniecohen/dafny/issues/973), and also the name of the type if a constant without an initializer needs it
// (https://github.com/erniecohen/dafny/issues/967). A type parameter without (0) can be instantiated with a type that has no
// default value, which still needs its name.

trait Tr {
  function Get(): int
}

newtype A extends Tr = x: int | 0 <= x < 100 {
  function Get(): int { 1000 + this as int }
}

newtype B extends Tr = x: int | 0 <= x < 100 {
  function Get(): int { 2000 + this as int }
}

newtype Positive extends Tr = x: int | 0 < x < 100 ghost witness 1 {
  function Get(): int { 3000 + this as int }
}

class Cell<T extends Tr> {
  static const k: array<(int, ghost T)>

  static method Say(t: T) {
    var r: Tr := t;
    print r.Get(), " ", k.Length, "\n";
  }
}

method Same<T extends Tr, U extends Tr>(t: T, u: U) returns (same: bool)
  ensures same == ((Cell<T>.k as object) == (Cell<U>.k as object))
{
  var r: Tr, s: Tr := t, u;
  print r.Get(), " ", s.Get(), " ";
  same := (Cell<T>.k as object) == (Cell<U>.k as object);
}

method Again<T extends Tr>(t: T) returns (same: bool)
  ensures same
{
  same := Same(t, t);
}

class Default<T(0) extends Tr> {
  static const d: array<T>
  static const e: T

  static method Say() {
    var r: Tr := e;
    print r.Get(), " ", d.Length, "\n";
  }
}

method Main() {
  var a: A := 7;
  var b: B := 7;
  var p: Positive := 7;
  Cell.Say(a);
  Cell.Say(b);
  Cell.Say(p);
  Default<A>.Say();
  Default<B>.Say();

  var same := Same(a, a);
  print same, "\n";
  same := Same(a, b);
  print same, "\n";
  same := Same(p, a);
  print same, "\n";
  same := Same(p, p);
  print same, "\n";
  same := Again(p);
  print same, "\n";
}
