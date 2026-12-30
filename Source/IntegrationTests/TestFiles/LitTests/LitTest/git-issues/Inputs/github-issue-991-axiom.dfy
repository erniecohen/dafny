// Under --additional-axioms, a trait function applied to a value of the derived newtype is the inherited function.
class C { var f: int }
trait Tr<X> {
  function F(x: X): int
  function R(o: C): int reads o
  opaque function O(): int
}
newtype Q<Y> extends Tr<Y> = x: int | 0 <= x < 100 {
  function F(x: Y): int { this as int + 1 }
  function R(o: C): int reads o { this as int + o.f }
  opaque function O(): int { this as int }
}
newtype QQ<Z> extends Tr<Z> = q: Q<Z> | q < 50

lemma Plain<Z>(q: QQ<Z>, z: Z) {
  var t: Tr<Z> := q;
  assert t.F(z) == q as int + 1; // error without the axiom
}
lemma Heap(q: QQ<bool>, o: C) {
  var t: Tr<bool> := q;
  assert t.R(o) == q as int + o.f; // error without the axiom
}
lemma Opaque(q: QQ<bool>) {
  reveal Q<bool>.O();
  var t: Tr<bool> := q;
  assert t.O() == q as int; // error without the axiom
}
// The vacuity controls: the axioms are instantiated, and false must not follow.
lemma PlainFalse<Z>(q: QQ<Z>, z: Z) {
  var t: Tr<Z> := q;
  var r := t.F(z);
  assert false; // error
}
lemma HeapFalse(q: QQ<bool>, o: C) {
  var t: Tr<bool> := q;
  var r := t.R(o);
  assert false; // error
}
lemma OpaqueFalse(q: QQ<bool>) {
  reveal Q<bool>.O();
  var t: Tr<bool> := q;
  var r := t.O();
  assert false; // error
}
