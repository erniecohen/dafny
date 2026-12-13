include "git-issue-374-reference-preconditions-decls.dfy"
include "git-issue-374-heap-decls.dfy"
class Cell { var x:int }
lemma SequenceOrder() {
 var f := (x:int) => [x,x+1];
 var g := (x:int) => [x+1,x];
 P.Arity1.Extensionality<int,seq<int>>(f,g);
}
lemma SequenceLength() {
 var f := (x:int) => [x];
 var g := (x:int) => [x,x];
 P.Arity1.Extensionality<int,seq<int>>(f,g);
}
lemma BagMultiplicity() {
 var f := (x:int) => multiset{x,x};
 var g := (x:int) => multiset{x};
 P.Arity1.Extensionality<int,multiset<int>>(f,g);
}
lemma BagElement() {
 var f := (x:int) => multiset{x};
 var g := (x:int) => multiset{x+1};
 P.Arity1.Extensionality<int,multiset<int>>(f,g);
}
lemma DifferentPreconditions() {
 var f := (x:int) requires x > 0 => [x];
 var g := (x:int) requires x >= 0 => [x];
 P.Arity1.Extensionality<int,seq<int>>(f,g);
}
lemma HeapOrder(c:Cell) {
 var f: () ~> seq<int> := () reads c => [c.x,c.x+1];
 var g: () ~> seq<int> := () reads c => [c.x+1,c.x];
 H.Arity0.Extensionality(f,g);
}
lemma HeapMultiplicity(c:Cell) {
 var f: () ~> multiset<int> := () reads c => multiset{c.x,c.x};
 var g: () ~> multiset<int> := () reads c => multiset{c.x};
 H.Arity0.Extensionality(f,g);
}
lemma DifferentReads(c:Cell,d:Cell) {
 var f: () ~> seq<int> := () reads c => [0];
 var g: () ~> seq<int> := () reads c,d => [0];
 H.Arity0.Extensionality(f,g);
}
lemma ReadsOutsidePrecondition(c:Cell,d:Cell) {
 var f: () ~> multiset<int> := () requires false reads c => multiset{0};
 var g: () ~> multiset<int> := () requires false reads c,d => multiset{0};
 H.Arity0.Extensionality(f,g);
}
lemma Snapshot(c:Cell) {
 var n := if c.x == 0 then 0 else 1;
 var f: () ~> seq<int> := () reads c => if c.x == 0 then [0] else [1];
 var g: () ~> seq<int> := () reads c => [n]; assert f() == g();
 H.Arity0.Extensionality(f,g);
}
lemma InvalidApplication(c:Cell) {
 var f: int ~> multiset<int> := (n:int) requires n > 0 reads c => multiset{c.x};
 assert |f(0)| == 1;
}
lemma SequenceFalse(c:Cell) {
 var f: () ~> seq<int> := () reads c => (if c.x == 0 then [0] else [1]) + [];
 var g: () ~> seq<int> := () reads c => if c.x == 0 then [0] else [1];
 H.Arity0.Extensionality(f,g);
 assert f == g && f() == g();
 assert false;
}
lemma MultisetFalse(c:Cell) {
 var f: () ~> multiset<int> := () reads c => multiset{c.x,c.x+1};
 var g: () ~> multiset<int> := () reads c => multiset{c.x+1,c.x};
 H.Arity0.Extensionality(f,g);
 assert f == g && f() == g();
 assert false;
}
lemma PureFalse() {
 var f: seq<int> -> seq<int> := (xs:seq<int>) => xs+[];
 var g: seq<int> -> seq<int> := (xs:seq<int>) => xs;
 P.Arity1.Extensionality<seq<int>,seq<int>>(f,g);
 assert f == g && f([0]) == g([0]);
 assert false;
}
