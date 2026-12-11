include "git-issue-374-emptiness-decls.dfy"
class Cell {}
lemma Nonempty() { assert (set i: int {:trigger Mark(i)} | i == 0 :: i) == {}; }
lemma NonemptyImage() { assert {} == (set i: int {:trigger Mark(i)} | 0 <= i < 3 :: 0); }
lemma EmptyNotEmpty() { assert (iset i: int {:trigger Mark(i)} | false :: i) != iset{}; }
lemma WrongDisplay() { assert (set i: int {:trigger Mark(i)} | 0 <= i < 0 :: i) == {42}; }
lemma WrongCommutedDisplay() { assert {42} == (set i: int {:trigger Mark(i)} | 0 <= i < 0 :: i); }
lemma InvalidImage() { var b := (set i: int | 0 <= i < 1 :: Quotient(i)) == {}; }
lemma InvalidRange() { var b := (set i: int | 0 <= i < 1 && Quotient(i) > 0 :: i) == {}; }
lemma DifferentPreconditions() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) => |xs|;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
}
lemma FiniteVacuity(c: Cell) {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f == g && f([c]) == 1;
 assert false;
}
lemma InfiniteVacuity(c: Cell) {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (iset i: int | 0 <= i < |xs| && xs[i] == null :: i) == iset{} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f == g && f([c]) == 1;
 assert false;
}
