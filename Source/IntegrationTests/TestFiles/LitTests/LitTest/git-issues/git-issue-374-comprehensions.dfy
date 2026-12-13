// RUN: %verify --solver-path "%review-z3" --cores 2 --verify-included-files --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --type-system-refresh=false --general-newtypes=false --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-comprehensions-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --type-system-refresh=false --general-newtypes=false --show-snippets=false "%S/Inputs/git-issue-374-comprehensions-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-reference-preconditions-decls.dfy"
class Cell {}
lemma Sets() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} == (set j: int | j < |xs| && 0 <= j && xs[j] == null :: j) => 0 + |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g);
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}
lemma Maps() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (map i: int | 0 <= i < |xs| :: xs[i]) == map[] => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires map[] == (map j: int | j < |xs| && 0 <= j :: xs[j]) => 0 + |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g);
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}
lemma GeneralMaps() {
  var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (map i: int | 0 <= i < |xs| :: i+1 := xs[i]) == map[] => |xs|;
  var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires map[] == (map j: int | j < |xs| && 0 <= j :: 1+j := xs[j]) => 0 + |xs|;
  assert P.Arity1.Pointwise<seq<Cell?>, int>(f, g);
  P.Arity1.Extensionality<seq<Cell?>, int>(f, g);
  assert f == g;
}
lemma SetBody() {
 var f: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i < |xs| :: xs[i];
 var g: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, set<Cell?>>(f,g);
 assert f == g;
}

lemma Generic<K(!new), A>(values: seq<K>) {
 var f: seq<A> --> int := (xs: seq<A>) requires (set k: K | k in values :: k) == {} => |xs|;
 var g: seq<A> --> int := (xs: seq<A>) requires {} == (set k: K | k in values :: k) => |xs| + 0;
 P.Arity1.Extensionality<seq<A>, int>(f,g);
 assert f == g;
}
lemma Captured(c: Cell) {
 var f: (seq<Cell?>, int) --> int := (xs: seq<Cell?>, n: int)
   requires (set i: int | 0 <= i < |xs| && xs[i] == c :: i) == {} => n;
 var g: (seq<Cell?>, int) --> int := (xs: seq<Cell?>, n: int)
   requires {} == (set j: int | j < |xs| && 0 <= j && xs[j] == c :: j) => 0+n;
 P.Arity2.Extensionality<seq<Cell?>, int, int>(f,g);
 assert f == g;
}
lemma Infinite() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>)
   requires (iset i: int | 0 <= i < |xs| && xs[i] == null :: i) == iset{} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>)
   requires iset{} == (iset j: int | j < |xs| && 0 <= j && xs[j] == null :: j) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f == g;
}
lemma InfiniteMap() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (imap i: int | 0 <= i < |xs| :: xs[i]) == imap[] => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires imap[] == (imap j: int | j < |xs| && 0 <= j :: xs[j]) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f == g;
}
lemma MapBody() {
 var f: seq<Cell?> -> bool := (xs: seq<Cell?>) => (map i: int | 0 <= i < |xs| :: i+1 := xs[i]) == map[];
 var g: seq<Cell?> -> bool := (xs: seq<Cell?>) => map[] == (map j: int | j < |xs| && 0 <= j :: 1+j := xs[j]);
 P.Arity1.Extensionality<seq<Cell?>, bool>(f,g);
 assert f == g;
}

method Main() {
 var c := new Cell;
 var f := (xs: seq<Cell?>) => |set i: int | 0 <= i < |xs| :: xs[i]|;
 var g := (xs: seq<Cell?>) => |map i: int | 0 <= i < |xs| :: i+1 := xs[i]|;
 print f([c, null, c]), " ", g([c, null, c]), "\n";
}
