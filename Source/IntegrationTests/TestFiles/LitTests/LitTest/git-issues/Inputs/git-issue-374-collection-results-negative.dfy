include "git-issue-374-reference-preconditions-decls.dfy"
class Cell {}
lemma DifferentValues() {
 var f: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map i: int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map j: int | 0 <= j < |xs| :: xs[j] == null;
 P.Arity1.Extensionality<seq<Cell?>, map<int, bool>>(f,g);
}
lemma DifferentKeys() {
 var f: int -> map<int, int> := n => map[0 := n];
 var g: int -> map<int, int> := n => map[1 := n];
 P.Arity1.Extensionality<int, map<int,int>>(f,g);
}
lemma DifferentSets() {
 var f: int -> set<int> := n => {n};
 var g: int -> set<int> := n => {n+1};
 P.Arity1.Extensionality<int,set<int>>(f,g);
}
lemma DifferentInfiniteSets() {
 var f: int -> iset<int> := n => iset{n};
 var g: int -> iset<int> := n => iset{n+1};
 P.Arity1.Extensionality<int,iset<int>>(f,g);
}
lemma DifferentInfiniteMaps() {
 var f: int -> imap<int,int> := n => imap[0 := n];
 var g: int -> imap<int,int> := n => imap[0 := n+1];
 P.Arity1.Extensionality<int,imap<int,int>>(f,g);
}
lemma DifferentPreconditions() {
 var f: int --> map<int,int> := n requires n >= 0 => map[0 := n];
 var g: int --> map<int,int> := n requires n > 0 => map[0 := n];
 P.Arity1.Extensionality<int,map<int,int>>(f,g);
}
lemma SetVacuity() {
 var f: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => (set i: int | 0 <= i < |xs| :: xs[i]) + {};
 var g: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, set<Cell?>>(f,g);
 assert f == g;
 assert false;
}
lemma MapVacuity() {
 var f: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map i: int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map j: int | j < |xs| && 0 <= j :: xs[j] != null;
 P.Arity1.Extensionality<seq<Cell?>, map<int, bool>>(f,g);
 assert f == g;
 assert false;
}
