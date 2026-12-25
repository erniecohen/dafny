// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings --legacy-iterator-new-set

// The old, unsound rule for updates in an iterator body: see github-issue-889.dfy.

class C { var f: int  constructor () ensures f == 0 { f := 0; } }

iterator It() yields (y: C?)
  yield ensures y != null && allocated(y) && y !in _new
  yield ensures |ys| == 1 ==> y.f == 1
  yield ensures |ys| == 2 ==> ys[0] != null && ys[0].f == 5
{
  var d := new C();
  d.f := 1;
  _new := {};
  yield d;
  d.f := 5;
  var e := new C();
  _new := {};
  yield e;
}

ghost method Grow(s: set<object>, d: object) modifies s

iterator Changes() yields (y: C?) {
  var d := new C();
  _new := {};
  yield d;
  Grow({this}, d);
  modify this;
  forall i: Changes? | i == this { i._new := *; }
}

method M()
  ensures false
  decreases *
{
  var i := new It();
  var b := i.MoveNext();
  if b {
    var d := i.y;
    assert i.ys == [d];
    b := i.MoveNext();
    if b {
      assert i.ys[0] == d;
      assert false;
    }
  }
  while true decreases * {}
}
