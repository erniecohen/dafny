// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// NONUNIFORM: verifies the opt-in source API and compares C# and JavaScript execution.
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false --verify-included-files "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-total-collection-results-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-total-collection-results-negative.dfy" >> "%t"
// RUN: %run --no-verify --target cs "%s" >> "%t"
// RUN: %run --no-verify --target js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-374-total-collection-decls.dfy"
import P = T
class Cell {}
lemma TotalMap() {
 var f: seq<Cell?> -> map<int,bool> := (xs:seq<Cell?>) => map i:int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> map<int,bool> := (xs:seq<Cell?>) => map j:int | j < |xs| && 0 <= j :: xs[j] != null;
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
 assert f == g;
}
lemma TotalSet() {
 var f: seq<Cell?> -> set<Cell?> := (xs:seq<Cell?>) => (set i:int | 0 <= i < |xs| :: xs[i]) + {};
 var g: seq<Cell?> -> set<Cell?> := (xs:seq<Cell?>) => set j:int | j < |xs| && 0 <= j :: xs[j];
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
 assert f == g;
}
lemma TotalSequence() {
 var f: seq<Cell?> -> seq<Cell?> := (xs:seq<Cell?>) => xs+[];
 var g: seq<Cell?> -> seq<Cell?> := (xs:seq<Cell?>) => xs;
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
 assert f == g;
}
lemma TotalBag() {
 var f: seq<Cell?> -> multiset<Cell?> := (xs:seq<Cell?>) => multiset(xs)+multiset{};
 var g: seq<Cell?> -> multiset<Cell?> := (xs:seq<Cell?>) => multiset(xs);
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
 assert f == g;
}

lemma TotalISet() {
 var f: seq<Cell?> -> iset<Cell?> := (xs:seq<Cell?>) => (iset i:int | 0 <= i < |xs| :: xs[i]) + iset{};
 var g: seq<Cell?> -> iset<Cell?> := (xs:seq<Cell?>) => iset j:int | j < |xs| && 0 <= j :: xs[j];
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
}
lemma TotalIMap() {
 var f: seq<Cell?> -> imap<int,bool> := (xs:seq<Cell?>) => imap i:int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> imap<int,bool> := (xs:seq<Cell?>) => imap j:int | j < |xs| && 0 <= j :: xs[j] != null;
 assert P.Arity1.Pointwise(f,g);
 P.Arity1.Extensionality(f,g);
}
lemma Binary(c: Cell?) {
 var f: (seq<Cell?>,bool) -> map<int,bool> := (xs:seq<Cell?>,b:bool) => map i:int | 0 <= i < |xs| :: b && xs[i] == c;
 var g: (seq<Cell?>,bool) -> map<int,bool> := (xs:seq<Cell?>,b:bool) => map j:int | j < |xs| && 0 <= j :: xs[j] == c && b;
 assert P.Arity2.Pointwise(f,g);
 P.Arity2.Extensionality(f,g);
}
lemma Nullary(xs:seq<Cell?>) {
 var f: () -> seq<Cell?> := () => xs+[];
 var g: () -> seq<Cell?> := () => xs;
 assert P.Arity0.Equal(f,g);
 P.Arity0.Extensionality(f,g);
}
lemma Fifth(xs:seq<Cell?>) {
 var f: (int,bool,real,int,bool) -> seq<Cell?> := (a:int,b:bool,c:real,d:int,e:bool) => xs+[];
 var g: (int,bool,real,int,bool) -> seq<Cell?> := (a:int,b:bool,c:real,d:int,e:bool) => xs;
 assert P.Arity5.Pointwise(f,g);
 P.Arity5.Extensionality(f,g);
}
lemma Projection(f: seq<Cell?> -> seq<Cell?>, g: seq<Cell?> -> seq<Cell?>, xs:seq<Cell?>)
 requires P.Arity1.Pointwise(f,g)
 ensures f(xs) == g(xs)
{}
method Main() {
 var c := new Cell;
 var xs:seq<Cell?> := [c,null,c];
 var f := (xs:seq<Cell?>) => map i:int | 0 <= i < |xs| :: xs[i] != null;
 var g := (xs:seq<Cell?>) => map j:int | j < |xs| && 0 <= j :: xs[j] != null;
 var a := (xs:seq<Cell?>) => xs+[];
 var b := (xs:seq<Cell?>) => xs;
 var u := (xs:seq<Cell?>) => multiset(xs)+multiset{};
 var v := (xs:seq<Cell?>) => multiset(xs);
 P.Arity1.Extensionality(f,g);
 P.Arity1.Extensionality(a,b);
 P.Arity1.Extensionality(u,v);
 expect f(xs)==g(xs) && |f(xs)|==3 && f(xs)[0] && !f(xs)[1];
 expect a(xs)==b(xs) && a(xs)==xs;
 expect u(xs)==v(xs) && u(xs)[c]==2 && u(xs)[null]==1;
 print |f(xs)|, " ", |a(xs)|, " ", u(xs)[c], " ", u(xs)[null], "\n";
}
