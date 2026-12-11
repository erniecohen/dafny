include "git-issue-374-reference-preconditions-decls.dfy"
class Cell { var value: int }

lemma DifferentPreconditions() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] == null) => |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g); // error: defined domains differ
}
lemma DifferentResults() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires !(exists i: int | 0 <= i < |xs| :: xs[i] == null) => |xs| + 1;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g); // error: values differ
}
lemma MissingCall() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires !(exists i: int | 0 <= i < |xs| :: xs[i] == null) => 0 + |xs|;
  assert f == g; // error: additional axioms alone still require an explicit call
}
lemma InvalidCall() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  assert f([null]) == 1; // error: a precondition fails
}
lemma LiveFalse(c: Cell) {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires !(exists i: int | 0 <= i < |xs| :: xs[i] == null) => 0 + |xs|;
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f([c]) == 1;
  assert false; // error: live equality with an inhabited, valid application
}
lemma BodyFalse(c: Cell) {
  var f: seq<Cell?> -> bool := (xs: seq<Cell?>) => forall i: int | 0 <= i < |xs| :: xs[i] != null;
  var g: seq<Cell?> -> bool := (xs: seq<Cell?>) => !(exists i: int | 0 <= i < |xs| :: xs[i] == null);
  P.Arity1.Extensionality<seq<Cell?>, bool>(f, g);
  assert f([c]);
  assert false; // error: live total equality
}
lemma ReferenceBinder() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall c: Cell? | c in xs :: c != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires !(exists c: Cell? | c in xs :: c == null) => |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g); // error: reference-containing binders stay outside the stronger rule
}
