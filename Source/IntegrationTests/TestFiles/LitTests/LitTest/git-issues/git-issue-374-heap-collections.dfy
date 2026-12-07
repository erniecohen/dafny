// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --function-collection-results --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-heap-collections-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-heap-collections-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --bprint "%t.off.bpl" --output "%t.off.js" "%S/Inputs/git-issue-374-heap-collections-gating.dfy" > "%t.gate.log"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --function-collection-results --bprint "%t.on.bpl" --output "%t.on.js" "%S/Inputs/git-issue-374-heap-collections-gating.dfy" >> "%t.gate.log"
// RUN: %diff "%t.off.bpl" "%t.on.bpl"

include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
lemma FiniteMap(c: Cell) {
 var f: () ~> map<int,bool> := () reads c => map[c.x := true, c.x+1 := false];
 var g: () ~> map<int,bool> := () reads c => map[c.x+1 := false, c.x := true];
 H.Arity0.Extensionality(f,g);
}
lemma FiniteSet(c: Cell) {
 var f: () ~> set<int> := () reads c => {c.x,c.x+1} + {};
 var g: () ~> set<int> := () reads c => {c.x+1,c.x};
 H.Arity0.Extensionality(f,g);
}
lemma InfiniteSet(c: Cell) {
 var f: () ~> iset<int> := () reads c => iset{c.x,c.x+1} + iset{};
 var g: () ~> iset<int> := () reads c => iset{c.x+1,c.x};
 H.Arity0.Extensionality(f,g);
}
lemma InfiniteMap(c: Cell) {
 var f: () ~> imap<int,bool> := () reads c => imap[c.x := true, c.x+1 := false];
 var g: () ~> imap<int,bool> := () reads c => imap[c.x+1 := false, c.x := true];
 H.Arity0.Extensionality(f,g);
}
lemma Argument() {
 var f: Cell ~> set<int> := (c: Cell) reads c => {c.x,c.x+1}+{};
 var g: Cell ~> set<int> := (c: Cell) reads c => {c.x+1,c.x};
 assert H.Arity1.Pointwise<Cell, set<int>>(f,g);
 H.Arity1.Extensionality<Cell, set<int>>(f,g);
 assert f == g;
}
lemma Binary(c: Cell) {
 var f: (Cell,int) ~> map<int,bool> := (d: Cell,n: int) requires n > 0 reads c,d => map[n:=c.x>d.x,n+1:=false];
 var g: (Cell,int) ~> map<int,bool> := (d: Cell,n: int) requires 0 < n reads c,d => map[n+1:=false,n:=c.x>d.x];
 H.Arity2.Extensionality<Cell,int,map<int,bool>>(f,g);
 assert f == g;
}
lemma UndefinedResults(c: Cell) {
 var f: () ~> map<int,bool> := () requires false reads c => map[c.x:=true];
 var g: () ~> map<int,bool> := () requires false reads c => map[c.x+1:=false];
 H.Arity0.Extensionality(f,g);
 assert f == g;
}
method Main() {
 var c := new Cell;
 c.x := 3;
 var f: () ~> map<int,bool> := () reads c => map[c.x:=true,c.x+1:=false];
 var g: () ~> map<int,bool> := () reads c => map[c.x+1:=false,c.x:=true];
 H.Arity0.Extensionality(f,g);
 expect f() == g() && f()[3] && !g()[4];
 c.x := 9;
 expect f() == g() && f()[9] && !g()[10];
 print f() == g(), " ", f()[9], " ", |f()|, "\n";
}
