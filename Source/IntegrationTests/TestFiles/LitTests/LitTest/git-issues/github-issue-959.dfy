// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The override axiom of a generic newtype is triggered by the membership of the trait value in the newtype. Where a
// value whose representation isn't a box was converted to the trait, nothing mentioned that membership, and the
// override wasn't used, https://github.com/erniecohen/dafny/issues/959.

trait Q<T> { function f(): int }

newtype W<T> extends Q<T> = t: T | true witness * { function f(): int { 3 } }
newtype V<T> extends Q<T> = t: T | true witness * { function f(): int { 4 } }

predicate Good<T>(t: T)
newtype P<T> extends Q<T> = t: T | Good(t) witness * { function f(): int { 5 } }

method Int(w: W<int>) { var v: Q<int> := w; assert v.f() == 3; }
method Bool(w: W<bool>) { var v: Q<bool> := w; assert v.f() == 3; }
method Real(w: W<real>) { var v: Q<real> := w; assert v.f() == 3; }
method Bitvector(w: W<bv8>) { var v: Q<bv8> := w; assert v.f() == 3; }
method Seq(w: W<seq<int>>) { var v: Q<seq<int>> := w; assert v.f() == 3; }
method Nested(w: W<W<int>>) { var v: Q<W<int>> := w; assert v.f() == 3; }
method Param<T>(w: W<T>) { var v: Q<T> := w; assert v.f() == 3; }

function Three(q: Q<int>): int { q.f() }
function Six(): W<int> { 6 }

method Conversions(s: seq<W<int>>) requires |s| > 0 {
  var w: W<int> := 5;
  var v: Q<int> := w;
  assert v.f() == 3;
  v := 7 as W<int>;
  assert v.f() == 3;
  v := s[0];
  assert v.f() == 3;
  v := Six();
  assert v.f() == 3;
  assert Three(w) == 3;
  assert (w as Q<int>).f() == 3;
}

method Constrained(p: P<int>) {
  var v: Q<int> := p;
  assert v.f() == 5 && Good(p as int);
}

method Unconstrained(x: int) {
  var v: Q<int> := x as P<int>; // error: the constraint of P
}

method Wrong(w: W<int>) {
  var v: Q<int> := w;
  assert v.f() == 4; // error
}

method Unknown(q: Q<int>) {
  assert q.f() == 3; // error
}

// The memberships of the two boxes don't contradict each other
method Vacuity(w: W<int>, x: V<int>, p: P<int>) requires w as int == x as int == p as int {
  var a: Q<int>, b: Q<int>, c: Q<int> := w, x, p;
  assert a.f() == 3 && b.f() == 4 && c.f() == 5;
  assert false; // error
}
