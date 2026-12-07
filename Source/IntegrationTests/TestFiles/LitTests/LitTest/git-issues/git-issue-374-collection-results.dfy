// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --function-collection-results --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-collection-results-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --function-collection-results --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-collection-results-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --bprint "%t.off.bpl" --output "%t.off.js" "%S/Inputs/git-issue-374-collection-results-gating.dfy" > "%t.gate.log"
// RUN: %translate js --no-verify --additional-axioms=false --function-extensionality-axiom --function-collection-results --bprint "%t.on.bpl" --output "%t.on.js" "%S/Inputs/git-issue-374-collection-results-gating.dfy" >> "%t.gate.log"
// RUN: %diff "%t.off.bpl" "%t.on.bpl"

include "Inputs/git-issue-374-reference-preconditions-decls.dfy"
class Cell {}
lemma MapResult() {
 var f: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map i: int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> map<int, bool> := (xs: seq<Cell?>) => map j: int | j < |xs| && 0 <= j :: xs[j] != null;
 P.Arity1.Extensionality<seq<Cell?>, map<int, bool>>(f,g);
 assert f == g;
}
lemma InfiniteSetResult() {
 var f: seq<Cell?> -> iset<Cell?> := (xs: seq<Cell?>) => iset i: int | 0 <= i < |xs| :: xs[i];
 var g: seq<Cell?> -> iset<Cell?> := (xs: seq<Cell?>) => iset i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, iset<Cell?>>(f,g);
 assert f == g;
}
lemma SetUnionResult() {
 var f: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => (set i: int | 0 <= i < |xs| :: xs[i]) + {};
 var g: seq<Cell?> -> set<Cell?> := (xs: seq<Cell?>) => set i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, set<Cell?>>(f,g);
 assert f == g;
}
lemma InfiniteMapResult() {
 var f: seq<Cell?> -> imap<int, bool> := (xs: seq<Cell?>) => imap i: int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> -> imap<int, bool> := (xs: seq<Cell?>) => imap j: int | j < |xs| && 0 <= j :: xs[j] != null;
 P.Arity1.Extensionality<seq<Cell?>, imap<int, bool>>(f,g);
 assert f == g;
}
lemma InfiniteSetUnionResult() {
 var f: seq<Cell?> -> iset<Cell?> := (xs: seq<Cell?>) => (iset i: int | 0 <= i < |xs| :: xs[i]) + iset{};
 var g: seq<Cell?> -> iset<Cell?> := (xs: seq<Cell?>) => iset i: int | 0 <= i && i < |xs| :: xs[i];
 P.Arity1.Extensionality<seq<Cell?>, iset<Cell?>>(f,g);
 assert f == g;
}
lemma BinaryMapResult(c: Cell?) {
 var f: (seq<Cell?>, bool) -> map<int, bool> := (xs: seq<Cell?>, b: bool) => map i: int | 0 <= i < |xs| :: b && xs[i] == c;
 var g: (seq<Cell?>, bool) -> map<int, bool> := (xs: seq<Cell?>, b: bool) => map j: int | j < |xs| && 0 <= j :: xs[j] == c && b;
 P.Arity2.Extensionality<seq<Cell?>, bool, map<int, bool>>(f,g);
 assert f == g;
}

lemma PartialMapResult() {
 var f: seq<Cell?> --> map<int, bool> := (xs: seq<Cell?>) requires |xs| > 0 => map i: int | 0 <= i < |xs| :: xs[i] != null;
 var g: seq<Cell?> --> map<int, bool> := (xs: seq<Cell?>) requires 0 < |xs| => map j: int | j < |xs| && 0 <= j :: xs[j] != null;
 P.Arity1.Extensionality<seq<Cell?>, map<int, bool>>(f,g);
 assert f == g;
}
method Main() {
 var c := new Cell;
 var xs: seq<Cell?> := [c, null, c];
 var f := (xs: seq<Cell?>) => map i: int | 0 <= i < |xs| :: xs[i] != null;
 var g := (xs: seq<Cell?>) => map j: int | j < |xs| && 0 <= j :: xs[j] != null;
 var a := (xs: seq<Cell?>) => (set i: int | 0 <= i < |xs| :: xs[i]) + {};
 var b := (xs: seq<Cell?>) => set i: int | 0 <= i && i < |xs| :: xs[i];
 print f(xs) == g(xs), " ", f(xs)[0], " ", f(xs)[1], " ", |f(xs)|, "\n";
 print a(xs) == b(xs), " ", |a(xs)|, "\n";
}
