include "git-issue-374-total-collection-decls.dfy"
import P = T
class Cell {}
lemma DifferentSets() {
 var f: seq<Cell?> -> set<Cell?> := (xs:seq<Cell?>) => {};
 var g: seq<Cell?> -> set<Cell?> := (xs:seq<Cell?>) => {null};
 assert P.Arity1.Pointwise(f,g);
}
lemma DifferentMapValues() {
 var f := (xs:seq<Cell?>) => map[0 := false];
 var g := (xs:seq<Cell?>) => map[0 := true];
 assert P.Arity1.Pointwise(f,g);
}
lemma DifferentMapKeys() {
 var f := (xs:seq<Cell?>) => map[0 := true];
 var g := (xs:seq<Cell?>) => map[1 := true];
 assert P.Arity1.Pointwise(f,g);
}
lemma DifferentOrder() {
 var f := (n:int) => [n,n+1];
 var g := (n:int) => [n+1,n];
 assert P.Arity1.Pointwise(f,g);
}
lemma DifferentLength() {
 var f := (n:int) => [n];
 var g := (n:int) => [n,n];
 assert P.Arity1.Pointwise(f,g);
}
lemma DifferentMultiplicity() {
 var f := (n:int) => multiset{n};
 var g := (n:int) => multiset{n,n};
 assert P.Arity1.Pointwise(f,g);
}
lemma ProperSubdomain() {
 var f: int -> seq<int> := (n:int) => if n < 0 then [1] else [];
 var g: nat -> seq<int> := (n:nat) => [];
 assert P.Arity1.Pointwise<nat,seq<int>>(f,g);
 P.Arity1.Extensionality<nat,seq<int>>(f,g);
}
lemma MissingExplicitCall() {
 var f := (xs:seq<Cell?>) => xs+[];
 var g := (xs:seq<Cell?>) => xs;
 assert f == g; // Now positive: --additional-axioms enables extensionality.
}
lemma MapVacuity() {
 var f := (xs:seq<Cell?>) => map i:int | 0 <= i < |xs| :: xs[i] != null;
 var g := (xs:seq<Cell?>) => map j:int | j < |xs| && 0 <= j :: xs[j] != null;
 P.Arity1.Extensionality(f,g);
 assert f == g;
 assert f([])==map[];
 assert false;
}
lemma SequenceVacuity() {
 var f := (xs:seq<Cell?>) => xs+[];
 var g := (xs:seq<Cell?>) => xs;
 P.Arity1.Extensionality(f,g);
 assert f == g;
 assert f([])==[];
 assert false;
}
lemma BagVacuity() {
 var f := (xs:seq<Cell?>) => multiset(xs)+multiset{};
 var g := (xs:seq<Cell?>) => multiset(xs);
 P.Arity1.Extensionality(f,g);
 assert f == g;
 assert f([])==multiset{};
 assert false;
}
