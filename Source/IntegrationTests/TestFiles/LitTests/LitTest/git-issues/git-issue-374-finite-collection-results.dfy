// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --bprint "%t.all.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --function-collection-results --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-finite-collection-results-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-finite-collection-results-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --bprint "%t.off.bpl" --output "%t.off.js" "%S/Inputs/git-issue-374-finite-collection-results-gating.dfy" > "%t.gate.log"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --function-collection-results --bprint "%t.on.bpl" --output "%t.on.js" "%S/Inputs/git-issue-374-finite-collection-results-gating.dfy" >> "%t.gate.log"
// RUN: %diff "%t.off.bpl" "%t.on.bpl"

include "Inputs/git-issue-374-reference-preconditions-decls.dfy"
include "Inputs/git-issue-374-heap-decls.dfy"
class Cell { var x: int }
lemma SequenceIdentity() {
 var f: seq<Cell?> -> seq<Cell?> := (xs: seq<Cell?>) => xs + [];
 var g: seq<Cell?> -> seq<Cell?> := (xs: seq<Cell?>) => xs;
 P.Arity1.Extensionality<seq<Cell?>,seq<Cell?>>(f,g);
 assert f == g;
}
lemma MultisetIdentity() {
 var f: seq<Cell?> -> multiset<Cell?> := (xs: seq<Cell?>) => multiset(xs) + multiset{};
 var g: seq<Cell?> -> multiset<Cell?> := (xs: seq<Cell?>) => multiset(xs);
 P.Arity1.Extensionality<seq<Cell?>,multiset<Cell?>>(f,g);
 assert f == g;
}
lemma PartialSequence(c: Cell?) {
 var f: (seq<Cell?>,bool) --> seq<Cell?> := (xs: seq<Cell?>, b:bool) requires b => xs + [c];
 var g: (seq<Cell?>,bool) --> seq<Cell?> := (xs: seq<Cell?>, b:bool) requires b == true => (xs + []) + [c];
 P.Arity2.Extensionality<seq<Cell?>,bool,seq<Cell?>>(f,g);
 assert f == g;
}
lemma PartialBag(c: Cell?) {
 var f: seq<Cell?> --> multiset<Cell?> := (xs:seq<Cell?>) requires |xs| > 0 => multiset(xs) + multiset{c,c};
 var g: seq<Cell?> --> multiset<Cell?> := (xs:seq<Cell?>) requires 0 < |xs| => multiset{c,c} + multiset(xs);
 P.Arity1.Extensionality<seq<Cell?>,multiset<Cell?>>(f,g);
 assert f == g;
}
lemma HeapSequence(c: Cell) {
 var f: () ~> seq<int> := () reads c => (if c.x == 0 then [0] else [1]) + [];
 var g: () ~> seq<int> := () reads c => if c.x == 0 then [0] else [1];
 H.Arity0.Extensionality(f,g);
 assert f == g;
}
lemma CapturedSequence(c: Cell, xs:seq<Cell?>) {
 var f: () ~> seq<Cell?> := () reads c => xs+[];
 var g: () ~> seq<Cell?> := () reads c => xs;
 H.Arity0.Extensionality(f,g);
}
lemma HeapMultiset(c: Cell) {
 var f: () ~> multiset<int> := () reads c => multiset{c.x,c.x+1,c.x};
 var g: () ~> multiset<int> := () reads c => multiset{c.x,c.x,c.x+1};
 H.Arity0.Extensionality(f,g);
 assert f == g;
}
lemma HeapBinary() {
 var f: (Cell,int) ~> seq<int> := (c:Cell,n:int) requires n > 0 reads c => [if c.x == 0 then n else n+1] + [];
 var g: (Cell,int) ~> seq<int> := (c:Cell,n:int) requires 0 < n reads c => [if c.x == 0 then n else n+1];
 H.Arity2.Extensionality<Cell,int,seq<int>>(f,g);
 assert f == g;
}
lemma UndefinedSequence(c: Cell) {
 var f: () ~> seq<int> := () requires false reads c => [c.x];
 var g: () ~> seq<int> := () requires false reads c => [c.x+1,c.x];
 H.Arity0.Extensionality(f,g);
}
lemma UndefinedMultiset(c: Cell) {
 var f: () ~> multiset<int> := () requires false reads c => multiset{c.x};
 var g: () ~> multiset<int> := () requires false reads c => multiset{c.x,c.x};
 H.Arity0.Extensionality(f,g);
}
method Main() {
 var c := new Cell;
 c.x := 3;
 var f: () ~> seq<int> := () reads c => (if c.x == 0 then [0] else [1]) + [];
 var g: () ~> seq<int> := () reads c => if c.x == 0 then [0] else [1];
 var a: () ~> multiset<int> := () reads c => multiset{c.x,c.x+1,c.x};
 var b: () ~> multiset<int> := () reads c => multiset{c.x,c.x,c.x+1};
 H.Arity0.Extensionality(f,g);
 H.Arity0.Extensionality(a,b);
 expect f() == g() && f() == [1];
 expect a() == b() && a()[3] == 2 && a()[4] == 1;
 c.x := 0;
 expect f() == g() && f() == [0];
 expect a() == b() && a()[0] == 2 && a()[1] == 1;
 print f()[0], " ", a()[0], " ", a()[1], "\n";
}
