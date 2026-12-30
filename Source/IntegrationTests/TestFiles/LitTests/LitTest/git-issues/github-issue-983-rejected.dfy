// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --general-traits=datatype

// A recursive call with other type arguments than those of its caller is not a tail call if the compiled code passes a type
// descriptor for the type parameter (https://github.com/erniecohen/dafny/issues/983).

datatype C<+T(0)> = C(x: int) | D {
  method {:tailrecursion} M(n: nat) {
    if n != 0 {
      var c: C<seq<T>> := D;
      c.M(n - 1); // error: not a tail call
    }
  }
  function {:tailrecursion} F(n: nat, same: C<T>): int
    decreases n
  {
    if n == 0 then 0 else if n == 1 then same.F(n - 1, same) else
      var c: C<seq<T>> := D; c.F(n - 1, c) // error: not a tail call
  }
}

function {:tailrecursion} G<T(0)>(n: nat): int {
  if n == 0 then 0 else G<seq<T>>(n - 1) // error: not a tail call
}

class S<X, T(0)> {
  static function {:tailrecursion} G(n: nat): int {
    if n == 0 then 0 else 1
  }
  static function {:tailrecursion} H(n: nat): int {
    if n == 0 then 0 else S<X, seq<T>>.H(n - 1) // error: not a tail call
  }
  static function {:tailrecursion} Same(n: nat): int {
    if n == 0 then 0 else S<X, T>.Same(n - 1)
  }
  // the descriptors of a class are in the object, which changes with the call
  method {:tailrecursion} New(n: nat) {
    if n != 0 {
      var s := new S<X, seq<T>>;
      s.New(n - 1);
    }
  }
  function {:tailrecursion} Instance(n: nat, s: S<X, T>): int
    decreases n
  {
    if n == 0 then 0 else s.Instance(n - 1, s)
  }
}

trait Tr { }
trait Sub extends Tr { }

function {:tailrecursion} Bounded<T extends Tr>(n: nat): int {
  if n == 0 then 0 else Bounded<Sub>(n - 1) // error: not a tail call
}

// no type descriptor
function {:tailrecursion} Unconstrained<T>(n: nat): int {
  if n == 0 then 0 else Unconstrained<seq<T>>(n - 1)
}
