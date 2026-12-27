// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 --compilers cs,java,js,go,py "%s"
// Regression (https://github.com/erniecohen/dafny/issues/989): forall statements that assign the fields of "this"
// before "new;", which used to need a modifies clause.

trait Tr<X> extends object {
  var x: X
}

// This gives the ranges below a trigger
predicate Is(x: int, y: int) { x == y }

class C extends Tr<int> {
  var f: int
  var s: seq<int>

  constructor (n: int)
    ensures x == 3 && f == (if 0 < n then 7 else 1) && s == [3, 3, 9]
  {
    f, s := 1, [3];
    assert Is(0, 0) && Is(9, 9) && Is(3, 3);
    forall i | 0 <= i < n && Is(i, i) { f := 7; }
    forall i | i == 9 && Is(i, 9) { s := s + s + [i]; }
    forall i | i == 3 && Is(i, 3) { x := i; }
    new;
  }
}

method Main() {
  var c := new C(0);
  print c.f, " ", c.s, " ", c.x, "\n";
  c := new C(2);
  print c.f, " ", c.s, " ", c.x, "\n";
}
