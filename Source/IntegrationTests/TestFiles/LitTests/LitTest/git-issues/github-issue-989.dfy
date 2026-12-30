// RUN: %exits-with 4 %verify --allow-warnings --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" > "%t"
// RUN: %exits-with 4 %verify --allow-warnings --type-system-refresh --general-traits=datatype --general-newtypes "%s" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%S/Inputs/github-issue-989-unresolved.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh --general-traits=datatype --general-newtypes "%S/Inputs/github-issue-989-unresolved.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/989): before "new;", a forall statement assigned the field in
// the heap but not its stand-in, which proved false, and a read of an inherited field whose declared type is a type
// parameter crashed the verifier. Also, the attributes of an iterator's reads clause were not resolved.

predicate Any(o: object) { true }

// This gives the ranges below a trigger
predicate Is<T(==)>(x: T, y: T) { x == y }
function Twice(x: int): int { 2 * x }
ghost predicate IsOrdinal(x: ORDINAL, y: ORDINAL) { x == y }

class C {
  var f: int
  var s: seq<int>

  constructor False() modifies (iset o: object | Any(o)) ensures false {
    f := 1;
    assert Is(2, 2);
    forall i | i == 2 && Is(i, 2) { f := i; }
  } // error

  // no modifies clause is needed to assign the fields of the new object

  constructor Assigned() ensures f == 2 {
    f := 1;
    assert Is(2, 2);
    forall i | i == 2 && Is(i, 2) { f := i; }
  }

  constructor Calls() ensures f == 4 {
    assert Is(2, 2);
    forall i | i == 2 && Is(i, 2) { f := Twice(i); }
  }

  constructor NotAssigned(n: int) requires n <= 0 ensures f == 1 {
    f := 1;
    forall i | 0 <= i < n { f := 7; }
  }

  constructor MaybeAssigned(n: int) ensures f == 1 {
    f := 1;
    forall i | 0 <= i < n { f := 7; }
  } // error

  constructor ReadsPreviousValue() ensures s == [3, 3, 9] {
    s := [3];
    assert Is(9, 9);
    forall i | i == 9 && Is(i, 9) { s := s + s + [i]; }
  }

  constructor DifferentValues() {
    forall i | 0 <= i < 2 { f := i; } // error
  }

  constructor Arbitrary() ensures s == [4] {
    f, s := 1, [4];
    assert Is(0, 0);
    forall i | i == 0 && Is(i, 0) { f := *; }
    new;
    assert f == 1; // error
  }

  constructor InLoop(n: nat) {
    f := 0;
    for i := 0 to n {
      forall j | j == i && Is(j, i) { f := j; }
    }
    new;
    assert f == 0; // error
  }
}

class D {
  var a: array<int>
  var n: nat

  constructor SubsetType(b: array<int>) {
    a := b;
    forall i: int | i == -1 && Is(i, -1) { n := i; } // error
  }

  constructor ArbitraryOfSubsetType(b: array<int>) {
    a, n := b, 3;
    forall i | i == 0 && Is(i, 0) { n := *; }
    new;
    assert 0 <= n;
    assert n == 3; // error
  }

  constructor OtherObject(b: array<int>) requires b.Length == 5 modifies b ensures b[0] == 7 && b[1] == 8 {
    forall i | 0 <= i < 2 { b[i] := 7 + i; }
    a := b;
  }

  constructor OtherObjectNotModifiable(b: array<int>) requires b.Length == 5 {
    forall i | 0 <= i < 2 { b[i] := 7 + i; } // error
    a := b;
  }
}

class Undefined {
  var c: C // a value of type C isn't available by default

  constructor Defined(d: C) ensures c == d {
    assert Is(d, d);
    forall x: C | x == d && Is(x, d) { c := x; }
  }

  constructor MaybeUndefined(d: C, b: bool) {
    forall x: C | x == d && Is(x, d) && b { c := x; }
  } // error

  constructor ArbitraryIsUndefined(d: C) {
    assert Is(d, d);
    forall x: C | x == d && Is(x, d) { c := *; }
  } // error
}

type MaybeEmpty = x: int | false witness *

class PossiblyEmpty {
  var e: MaybeEmpty

  constructor ArbitraryIsUndefined() {
    assert Is(0, 0);
    forall i | i == 0 && Is(i, 0) { e := *; }
  } // error
}

class G {
  ghost var o: ORDINAL
  ghost constructor () ensures o == 5 {
    assert IsOrdinal(3, 3);
    forall i: ORDINAL | i == 3 && IsOrdinal(i, 3) { o := i + 2; }
  }
}

trait Tr<X> extends object {
  var x: X
  const c: X
}

class Int extends Tr<int> {
  var g: int

  constructor () ensures g == x == c == 1 {
    x := 1;
    c := x;
    g := c;
  }

  constructor Wrong() ensures g == 2 {
    x, c := 1, 5;
    g := x;
  } // error

  constructor Forall() ensures x == 2 {
    x, c := 1, 5;
    assert Is(2, 2);
    forall i | i == 2 && Is(i, 2) { x := i; }
  }
}

class Param<Y> extends Tr<seq<Y>> {
  var g: seq<Y>

  constructor (y: Y) ensures g == [y, y] {
    x := [y];
    c := x;
    g := x + x;
  }
}

class Ordinal extends Tr<ORDINAL> {
  ghost var g: ORDINAL

  ghost constructor () ensures g == 1 && x == 3 {
    x := 1;
    c := x;
    g := c;
    assert IsOrdinal(3, 3);
    forall i: ORDINAL | i == 3 && IsOrdinal(i, 3) { x := i; }
  }
}

newtype Small = i: int | 0 <= i < 10

class OfNewtype extends Tr<Small> {
  var g: Small

  constructor () ensures g == 1 && x == 3 {
    x := 1;
    c := x;
    g := c;
    assert Is<Small>(3, 3);
    forall i: Small | i == 3 && Is(i, 3) { x := i; }
  }
}

iterator ReadsAttribute(b: bool) reads {:myAttribute if b then 1 else 2} {} {
}

class Node {
  var k: int
  var n: nat

  // The field of another object is in the heap
  constructor OtherObject(o: Node) modifies o ensures o.k == 2 && k == 1 {
    k := 1;
    assert Is(2, 2);
    forall i | i == 2 && Is(i, 2) { o.k := i; }
  }

  constructor ArbitraryHasType() ensures 0 <= k {
    assert Is(0, 0);
    forall i | i == 0 && Is(i, 0) { n := *; }
    k := n;
    n := 3;
  }
}
