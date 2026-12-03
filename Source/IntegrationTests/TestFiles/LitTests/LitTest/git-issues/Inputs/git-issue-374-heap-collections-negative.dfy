include "git-issue-374-heap-decls.dfy"
class Cell { var x: int }
lemma DifferentMapValue(c: Cell) {
 var f: () ~> map<int,bool> := () reads c => map[c.x:=true];
 var g: () ~> map<int,bool> := () reads c => map[c.x:=false];
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentMapKey(c: Cell) {
 var f: () ~> map<int,bool> := () reads c => map[c.x:=true];
 var g: () ~> map<int,bool> := () reads c => map[c.x+1:=true];
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentSet(c: Cell) {
 var f: () ~> set<int> := () reads c => {c.x};
 var g: () ~> set<int> := () reads c => {c.x+1};
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentInfiniteSet(c: Cell) {
 var f: () ~> iset<int> := () reads c => iset{c.x};
 var g: () ~> iset<int> := () reads c => iset{c.x+1};
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentInfiniteMap(c: Cell) {
 var f: () ~> imap<int,bool> := () reads c => imap[c.x:=true];
 var g: () ~> imap<int,bool> := () reads c => imap[c.x:=false];
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentPrecondition(c: Cell) {
 var f: () ~> set<int> := () requires c.x > 0 reads c => {c.x};
 var g: () ~> set<int> := () requires c.x >= 0 reads c => {c.x};
 assert H.Arity0.Pointwise(f,g);
}
lemma DifferentReads(c: Cell,d: Cell)
 requires c != d
{
 var f: () ~> set<int> := () requires false reads c => {};
 var g: () ~> set<int> := () requires false reads d => {};
 assert H.Arity0.Pointwise(f,g);
}
lemma CurrentSnapshot(c: Cell) {
 var snapshot := c.x;
 var f: () ~> set<int> := () reads c => {c.x};
 var g: () ~> set<int> := () reads c => {snapshot};
 assert H.Arity0.Pointwise(f,g);
}
lemma InvalidApplication(c: Cell)
 requires c.x <= 0
{
 var f: () ~> map<int,bool> := () requires c.x > 0 reads c => map[c.x:=true];
 var g: () ~> map<int,bool> := () requires 0 < c.x reads c => map[c.x:=true];
 H.Arity0.Extensionality(f,g);
 var result := f();
}
lemma DifferentDomains(c: Cell) {
 var f: int ~> set<int> := (n: int) reads c => {n,c.x};
 var g: nat ~> set<int> := (n: nat) reads c => {n,c.x};
 H.Arity1.Extensionality<nat,set<int>>(f,g);
}
lemma MapVacuity(c: Cell) {
 var f: () ~> map<int,bool> := () reads c => map[c.x:=true,c.x+1:=false];
 var g: () ~> map<int,bool> := () reads c => map[c.x+1:=false,c.x:=true];
 H.Arity0.Extensionality(f,g);
 assert f == g && f()[c.x] && !g()[c.x+1];
 assert false;
}
lemma InfiniteVacuity(c: Cell) {
 var f: () ~> iset<int> := () reads c => iset{c.x,c.x+1}+iset{};
 var g: () ~> iset<int> := () reads c => iset{c.x+1,c.x};
 H.Arity0.Extensionality(f,g);
 assert f == g && c.x in f() && c.x+1 in g();
 assert false;
}
lemma ArgumentVacuity(c: Cell) {
 var f: Cell ~> set<int> := (d: Cell) reads d => {d.x,d.x+1}+{};
 var g: Cell ~> set<int> := (d: Cell) reads d => {d.x+1,d.x};
 assert H.Arity1.Pointwise<Cell,set<int>>(f,g);
 H.Arity1.Extensionality<Cell,set<int>>(f,g);
 assert f == g && c.x in f(c);
 assert false;
}
