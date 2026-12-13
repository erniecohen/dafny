// RUN: %verify --solver-path "%review-z3" --cores 2 --verify-included-files --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --type-system-refresh=false --general-newtypes=false --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-reference-preconditions-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --type-system-refresh=false --general-newtypes=false --show-snippets=false "%S/Inputs/git-issue-374-reference-preconditions-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-reference-preconditions-decls.dfy"

class Cell {}
datatype Index = Index(i: int)

lemma Sequences() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires !(exists i: int | 0 <= i < |xs| :: xs[i] == null) => 0 + |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g);
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}

lemma BodyQuantifiers() {
  var f: seq<Cell?> -> bool := (xs: seq<Cell?>) => forall i: int | 0 <= i < |xs| :: xs[i] != null;
  var g: seq<Cell?> -> bool := (xs: seq<Cell?>) => !(exists i: int | 0 <= i < |xs| :: xs[i] == null);
  P.Arity1.Extensionality<seq<Cell?>, bool>(f, g);
  assert f == g;
}

lemma Nested(c: Cell) {
  var f: (seq<Cell?>, int) --> int := (xs: seq<Cell?>, n: int)
    requires (forall i: int | 0 <= i < |xs| :: forall j: int | i <= j < |xs| :: xs[i] != c && xs[j] != c) => n;
  var g: (seq<Cell?>, int) --> int := (xs: seq<Cell?>, n: int)
    requires (forall i: int | 0 <= i < |xs| :: xs[i] != c) => n + 0;
  P.Arity2.Extensionality<seq<Cell?>, int, int>(f, g);
  assert f == g;
}

lemma DatatypeBinder() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>)
    requires (forall k: Index | 0 <= k.i < |xs| :: xs[k.i] != null) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>)
    requires !(exists k: Index | 0 <= k.i < |xs| :: xs[k.i] == null) => |xs| + 0;
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}

lemma Generic<K(!new), A>(test: K -> bool) {
  var f: seq<A> --> int := (xs: seq<A>) requires (forall k: K :: test(k)) => |xs|;
  var g: seq<A> --> int := (xs: seq<A>) requires !(exists k: K :: !test(k)) => |xs| + 0;
  P.Arity1.Extensionality<seq<A>, int>(f, g);
  assert f == g;
}

predicate PureCell(c: Cell?) { c == null || c != null }
lemma CallsInQuantifiers() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>)
    requires (forall i: int | 0 <= i < |xs| :: PureCell(xs[i])) => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>)
    requires !(exists i: int | 0 <= i < |xs| :: !PureCell(xs[i])) => 0 + |xs|;
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}

method Main() {
  var c := new Cell;
  var f := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs|;
  assert f.requires([c, c]);
  assert f([c, c]) == 2;
  print f([c, c]), "\n";
}
