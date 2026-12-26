// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings

// See github-issue-889.dfy. An iterator may update its own objects, as long as they are in _new.

class C {
  var f: int
  ghost var g: int
  constructor () ensures f == 0 { f := 0; }
  method Set() modifies this ensures f == 5 { f := 5; }
}

iterator StraightLine(c: C, s: set<object>) yields (y: C?)
  modifies c, s
{
  var d := new C();
  var a := new int[3];
  var m := new int[3, 3];
  c.f := 1;
  modify s;
  d.Set();
  yield d;
  c.f := 2;
  modify s;
  c.Set();
  d.f := 5;
  a[0], m[0, 0] := 5, 5;
  forall i | 0 <= i < 3 { a[i] := 5; }
  modify d;
  modify d { d.f := 5; }
  opaque modifies d { d.Set(); }
  yield d;
  _new := _new - {d};
  a[0] := 6;
  _new := {};
  var e := new C();
  e.f := 5;
  assert e in _new && d !in _new;
  yield e;
  e.f := 6;
}

// Since nothing in the loop can remove d from _new, no invariant is needed.
iterator LoopWithoutInvariant() yields (y: int) {
  var d := new C();
  while true {
    d.f := d.f + 1;
    var e := new C();
    e.Set();
    modify d;
    yield d.f;
    d.Set();
  }
}

iterator LoopThatUpdatesNew() yields (y: int) {
  var d := new C();
  while true
    invariant d in _new
  {
    _new := {d};
    d.f := d.f + 1;
    yield d.f;
  }
}

iterator OpaqueBlock() yields (y: int) {
  var d := new C();
  opaque modifies this, d ensures d in _new { d.f := 3; yield 0; }
  d.f := 4;
}

iterator Loop() yields (y: int) {
  var d := new C();
  while true
    invariant d in _new
  {
    d.f := d.f + 1;
    yield d.f;
    d.Set();
  }
}

iterator LoopWithModifies() yields (y: int) {
  var d := new C();
  while true
    invariant d in _new
    modifies d, this`y
  {
    d.f := d.f + 1;
    yield d.f;
  }
}

// Here, _new is known only to grow, since it is not in the modifies clause of the loop.
iterator LoopWithModifiesOnly() yields (y: int) {
  var d := new C();
  while true
    modifies d, this`y
  {
    d.f := d.f + 1;
    yield d.f;
  }
}

// No invariant is needed in a loop that does not yield.
iterator LoopWithoutYield() yields (y: int) {
  while true {
    var d := new C();
    var i := 0;
    while i < 10 {
      d.f := d.f + i;
      i := i + 1;
    }
    yield d.f;
    d.f := 0;
  }
}

class Node {
  var next: Node?
  constructor () ensures next == null { next := null; }
}

iterator List() yields (y: int) {
  var n := new Node();
  ghost var all := {n};
  while true
    invariant n in all && all <= _new
  {
    var m := new Node();
    n.next := m;
    n, all := m, all + {m};
    yield 0;
  }
}

iterator Nested() yields (y: int) {
  var i := new Loop();
  while true
    invariant i.Valid() && i in _new && i._new <= _new && i._modifies == {}
  {
    var more := i.MoveNext();
    if !more { break; }
    yield i.y;
  }
}

ghost method ShrinkNew(i: Shrinking)
  modifies i
  ensures i._new <= old(i._new)

iterator Shrinking() yields (y: int) {
  var d := new C();
  ShrinkNew(this);
  yield 0;
  ShrinkNew(this);
  if d in _new { d.g := 5; }
}
