// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings --error-limit:0

// MoveNext may modify the objects that are in _new when it is called. The body of the iterator may update other objects
// that it has allocated only if it allocated them since then.

class C {
  var f: int
  ghost var g: int
  constructor () ensures f == 0 { f := 0; }
  method Set() modifies this ensures f == 5 { f := 5; }
}

// The program of the issue. This body would let M prove false.
iterator It() yields (y: C?)
  yield ensures y != null && allocated(y) && y !in _new
  yield ensures |ys| == 1 ==> y.f == 1
  yield ensures |ys| == 2 ==> ys[0] != null && ys[0].f == 5
{
  var d := new C();
  d.f := 1;
  _new := {};
  yield d;
  d.f := 5; // error
  var e := new C();
  _new := {};
  yield e;
}

method M() {
  var i := new It();
  var b := i.MoveNext();
  if b {
    var d := i.y;
    assert i.ys == [d];
    b := i.MoveNext();
    if b {
      assert i.ys[0] == d;
      assert d.f == 1;
      assert false;
    }
  }
}

iterator AddBack() yields (y: C?) {
  var d := new C();
  _new := {};
  yield d;
  _new := _new + {d}; // error: _new may only shrink
  d.f := 5;
}

ghost method Grow(s: set<object>, d: object) modifies s

iterator AddBackByCall() yields (y: C?) {
  var d := new C();
  _new := {};
  yield d;
  Grow({this}, d); // error
  if d in _new { d.g := 5; }
}

iterator AddBackByModify() yields (y: C?) {
  var d := new C();
  _new := {};
  yield d;
  modify this; // error
  if d in _new { d.g := 5; }
}

iterator AddBackByForall() yields (y: C?) {
  var d := new C();
  _new := {};
  yield d;
  forall i: AddBackByForall? | i == this { i._new := *; } // error: _new may only shrink
  if d in _new { d.g := 5; }
}

iterator Statements() yields (y: C?) {
  var d := new C();
  var a := new int[3];
  var m := new int[3, 3];
  var j := 0;
  _new := {};
  yield d;
  if
  case true => d.f := 5; // error
  case true => a[0] := 5; // error
  case true => m[0, 0] := 5; // error
  case true => d.Set(); // error
  case true => modify d; // error
  case true => forall i | 0 <= i < 3 { a[i] := 5; } // error
  case true => modify d { d.f := 5; } // error
  case true => while j < 3 modifies d { d.f, j := 5, j + 1; } // error
  case true => opaque modifies d { d.f := 5; } // error
  case true => d.f, y := 5, null; // error
  case true => d.f :| assume d.f == 5; // error
}

// Even before the first yield, an object allocated since the iterator was created need not be one of its own.
class Holder { var c: C? }

iterator Late(h: Holder) yields (y: int)
{
  if h.c != null && !old(allocated(h.c)) {
    h.c.g := 7; // error
  }
}

// After an iteration of a loop, an object is known to be in _new only if nothing in the loop may remove it. (Some loops also fail to maintain fresh(_new), as before.)
ghost method Shrink(i: object, d: C) modifies i
ghost method ShrinkAll(s: set<object>, d: C) modifies s
ghost method ShrinkOwn(i: Loops) modifies i
ghost method GetSet() returns (s: set<object>)
iterator Loops() yields (y: int) {
  var d := new C();
  if
  case true => while y < 9 { yield; _new := {}; assert d !in _new; }
    d.f := 1; // error
  case true => while y < 9 { yield; if y == 3 { ghost var t := this; t._new := {}; } }
    d.f := 1; // error
  case true => while y < 9 { yield; forall i: Loops? | i == this { i._new := {}; } }
    d.f := 1; // error
  case true => while { case y < 9 => yield; _new :| assume _new == {}; }
    d.f := 1; // error
  case true => while y < 9 { yield; ghost var x; x, _new := 3, {}; }
    d.f := 1; // error
  case true => while y < 9 { yield; for i := 0 to 3 { label L: { opaque modifies this { _new := {}; } } } }
    d.f := 1; // error
  case true => while y < 9 { yield; Shrink(this, d); }
    d.f := 1; // error
  case true => while y < 9 { yield; ShrinkAll({this}, d); }
    d.f := 1; // error
  case true => while y < 9 { yield; ShrinkOwn(this); }
    d.f := 1; // error
  case true => while y < 9 { yield; modify this; }
    d.f := 1; // error
  case true => while y < 9 { yield; _new := GetSet(); } // error: _new may only shrink
    d.f := 1; // error
  case true => while y < 9 { yield; while y == 3 }
    d.f := 1; // error
  case true => opaque modifies this { _new := {}; yield; }
    d.f := 1; // error
  // The code after an opaque block with "modifies this" does not know that the block leaves d in _new.
  case true => opaque modifies this { yield; }
    d.f := 1; // error
}

// Inherited code is checked again, since a refinement may remove an object from _new.
module A {
  class C { ghost var f: int }
  iterator It() yields (y: C?) {
    var d := new C;
    assert true;
    yield d;
    d.f := 5;
  }
}

module B refines A {
  iterator It ... {
    ...;
    assert ...;
    _new := {};
    ...; // error, for the inherited assignment
  }
}

// The checks do not make the bodies vacuous.
iterator Vacuity() yields (y: int) {
  var d := new C();
  yield 1;
  d.f := 5;
  d.Set();
  Grow({this}, d);
  assert false; // error (and the call is an error, too)
}
