include "git-issue-374-reference-preconditions-decls.dfy"
class Cell {}
lemma DifferentPreconditions() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] != null :: i) == {} => |xs|;
 assert P.Arity1.Pointwise<seq<Cell?>, int>(f,g); // error: domains differ
}
lemma DifferentResults() {
 var f: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i < |xs| :: xs[i];
 var g: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => {null};
 assert P.Arity1.Pointwise<seq<Cell?>, set<Cell?>>(f,g); // error: results differ
}
lemma MissingCall() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} == (set j: int | j < |xs| && 0 <= j && xs[j] == null :: j) => 0 + |xs|;
 assert f == g; // Now positive: --additional-axioms enables extensionality.
}
lemma InvalidCall() {
 var f := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 assert f([null]) == 1; // error: precondition fails
}
lemma LivePartial(c: Cell) {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} == (set j: int | j < |xs| && 0 <= j && xs[j] == null :: j) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f([c]) == 1;
 assert false; // error: equality and a valid application are live
}
lemma LiveTotal(c: Cell) {
 var f: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i < |xs| :: xs[i];
 var g: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, set<Cell?>>(f,g);
 var result := f([c]);
 assert |[c]| == 1;
 assert false; // error: total equality is live
}
lemma ReferenceSetBinder() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set c: Cell? | c in xs :: c) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} == (set c: Cell? | c in xs :: c) => |xs|;
 assert P.Arity1.Pointwise<seq<Cell?>, int>(f,g); // error: reference-containing binders remain outside the rule
}
lemma ReferenceMapBinder() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (map c: Cell? | c in xs :: 0) == map[] => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires map[] == (map c: Cell? | c in xs :: 0) => |xs|;
 assert P.Arity1.Pointwise<seq<Cell?>, int>(f,g); // error: reference-containing binders remain outside the rule
}
lemma ConflictingKeys() {
 var f: seq<Cell?> -> map<int, Cell?> := (xs: seq<Cell?>) => map i: int | 0 <= i < |xs| :: 0 := xs[i]; // error: equal keys may have different values
}

lemma LiveMap(c: Cell) {
 var f: seq<Cell?> -> bool := (xs: seq<Cell?>) => (map i: int | 0 <= i < |xs| :: i+1 := xs[i]) == map[];
 var g: seq<Cell?> -> bool := (xs: seq<Cell?>) => map[] == (map j: int | j < |xs| && 0 <= j :: 1+j := xs[j]);
 P.Arity1.Extensionality<seq<Cell?>, bool>(f,g);
 var result := f([c]);
 assert false; // error: map-derived equality and application remain live
}
