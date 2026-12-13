// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --set-comprehension-emptiness --heap-free-lambda-facts --show-snippets=false --verify-included-files "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --set-comprehension-emptiness --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --set-comprehension-emptiness --heap-free-lambda-facts --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --set-comprehension-emptiness --heap-free-lambda-facts --show-snippets=false "%S/Inputs/git-issue-374-emptiness-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --set-comprehension-emptiness --heap-free-lambda-facts --show-snippets=false --type-system-refresh=false --general-newtypes=false "%S/Inputs/git-issue-374-emptiness-negative.dfy" >> "%t"
// RUN: %run --no-verify --target:cs "%s" >> "%t"
// RUN: %run --no-verify --target:js "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.off.bpl" --output "%t.gate.off.js" "%S/Inputs/git-issue-374-emptiness-gating.dfy" > "%t.gate.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=false --bprint "%t.gate.on.bpl" --output "%t.gate.on.js" --set-comprehension-emptiness "%S/Inputs/git-issue-374-emptiness-gating.dfy" > "%t.gate.on.log"
// RUN: %diff "%t.gate.off.bpl" "%t.gate.on.bpl"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=true --bprint "%t.excluded.off.bpl" --output "%t.excluded.off.js" "%S/Inputs/git-issue-374-emptiness-excluded.dfy" > "%t.excluded.off.log"
// RUN: %translate js --no-verify --allow-warnings --additional-axioms=true --bprint "%t.excluded.on.bpl" --output "%t.excluded.on.js" --set-comprehension-emptiness "%S/Inputs/git-issue-374-emptiness-excluded.dfy" > "%t.excluded.on.log"
// RUN: %diff "%t.excluded.off.bpl" "%t.excluded.on.bpl"

include "Inputs/git-issue-374-emptiness-decls.dfy"
class Cell {}

lemma EmptySetVsForall() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => 0 + |xs|;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
 assert f == g;
}
lemma ImageSetVsForall() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} == (set i: int | 0 <= i < |xs| && xs[i] == null :: i+1) => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => 0 + |xs|;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
}
lemma InfiniteVsForall() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires (iset i: int | 0 <= i < |xs| && xs[i] == null :: i) == iset{} => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => 0 + |xs|;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
}
lemma NonemptyVsExists() {
 var f: seq<Cell?> --> int := (xs: seq<Cell?>) requires {} != (set i: int | 0 <= i < |xs| && xs[i] == null :: i) => |xs|;
 var g: seq<Cell?> --> int := (xs: seq<Cell?>) requires (exists i: int | 0 <= i < |xs| :: xs[i] == null) => |xs| + 0;
 P.Arity1.Extensionality<seq<Cell?>, int>(f,g);
}
lemma Binary(c: Cell?) {
 var f: (seq<Cell?>, bool) --> int := (xs: seq<Cell?>, b: bool)
   requires (set i: int | 0 <= i < |xs| && xs[i] == c && b :: i) == {} => |xs|;
 var g: (seq<Cell?>, bool) --> int := (xs: seq<Cell?>, b: bool)
   requires (forall i: int | 0 <= i < |xs| :: xs[i] != c || !b) => |xs| + 0;
 P.Arity2.Extensionality<seq<Cell?>, bool, int>(f,g);
}
lemma DomainAndEmptyImage() {
 assert (set n: nat {:trigger Mark(n)} | n < 0 :: n) == {};
 assert (iset n: nat {:trigger Mark(n)} | n < 0 :: n) == iset{};
 assert (set b: bool {:trigger Mark(b)} :: 0) != {};
 assert (set i: int {:trigger Quotient(i)} | 0 <= i < 0 :: Quotient(i)) == {};
}
lemma TwoBinders(xs: seq<int>)
  requires |xs| == 0
{
 assert (set i, j: int | 0 <= i < |xs| && 0 <= j < |xs| :: xs[i] + xs[j]) == {};
}
method Main() {
 var c := new Cell;
 var f := (xs: seq<Cell?>) requires (set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {} => |xs|;
 var g := (xs: seq<Cell?>) requires (forall i: int | 0 <= i < |xs| :: xs[i] != null) => |xs| + 0;
 print f([c,c]), " ", g([c,c]), "\n";
 var bad: seq<Cell?> := [c, null];
 print (set i: int | 0 <= i < |bad| && bad[i] == null :: i) == {}, " ", (forall i: int | 0 <= i < |bad| :: bad[i] != null), "\n";
}
