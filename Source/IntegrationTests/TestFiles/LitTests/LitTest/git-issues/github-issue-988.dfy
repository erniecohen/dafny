// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=true "%s" >> "%t"
// RUN: %exits-with 4 %verify --legacy-object-subset-types "%s" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-988-ghost.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=true "%S/Inputs/github-issue-988-ghost.dfy" >> "%t"
// RUN: %resolve --legacy-object-subset-types "%S/Inputs/github-issue-988-ghost.dfy" >> "%t"
// RUN: %exits-with 4 %verify --show-proof-obligation-expressions "%S/Inputs/github-issue-988-frame.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Any non-null reference was taken to be a value of any subset type of "object" (https://github.com/erniecohen/dafny/issues/988).

class C {
  const x: int
  constructor (x: int) ensures this.x == x { this.x := x; }
}
trait T extends object { }

type Never = o: object | false witness *
type IsC = o: object | o is C witness *
type BigC = o: IsC | (o as C).x > 10 witness *

method Impossible(s: Never) ensures false { }

datatype Holder = Holder(s: Never)

method BadArgument(o: object) { Impossible(o); } // error
method BadClass(c: C) { Impossible(c); } // error
method BadTrait(t: T) { Impossible(t); } // error
method BadNullable(n: object?) requires n != null { Impossible(n); } // error
method BadAssignment(t: T) { var s: IsC := t; } // error
method BadOuterConstraint(c: C) { var s: BigC := c; } // error
method BadDatatypeValue(o: object) { var h := Holder(o); } // error
method BadSequenceDisplay(o: object) { var s: seq<Never> := [o]; } // error
method BadConversion(o: object) { var s := o as Never; } // error
method BadTypeTest(o: object) { assert o is Never; } // error
method BadClassTypeTest(c: C) { assert c is BigC; } // error

method BadSubsetToSubset(s: IsC) { var b: BigC := s; } // error
method BadSequence(s: seq<object>) { var b: seq<Never> := s; } // error

// Controls

method Good(o: object, c: C, t: T, b: BigC, s: seq<BigC>) {
  var i: IsC := c;
  i := b;
  var o': object := b;
  o' := i;
  var o'': object? := b;
  var si: seq<IsC> := s;
  var so: seq<object> := s;
  assert (b as C).x > 10;
  assert c is IsC && b is IsC && o is object;
  if c.x > 10 {
    var b': BigC := c;
    assert (c as object) is BigC;
  }
  if o is IsC {
    var d: C := o as C;
  }
  if * {
    assert !(t is Never);
  } else {
    assert false; // error: checks that the assumptions above are consistent
  }
}
