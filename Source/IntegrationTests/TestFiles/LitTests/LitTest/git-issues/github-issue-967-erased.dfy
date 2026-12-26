// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// A constant without an initializer (https://github.com/erniecohen/dafny/issues/967) has one value for each instantiation of its
// class, also if the only constant of the program mentions the type parameter only in a part of its type that is erased.

class Cell<T(0)> {
  static const k: array<(int, ghost T)>
}

method Same<T(0), U(0)>() returns (same: bool)
  ensures same == ((Cell<T>.k as object) == (Cell<U>.k as object))
{
  same := (Cell<T>.k as object) == (Cell<U>.k as object);
}

method Main() {
  assert (Cell<int>.k as object) != (Cell<bool>.k as object);
  var same := Same<int, int>();
  var different := Same<int, bool>();
  print same, " ", different, "\n";
}
