// RUN: %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 2 --function-extensionality-axiom --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --show-snippets=false "%s" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --additional-axioms --show-snippets=false "%S/Inputs/git-issue-716-negative.dfy" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 2 --function-extensionality-axiom --show-snippets=false "%S/Inputs/git-issue-716-negative.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

lemma Extensionality(f: int -> int, g: int -> int)
  requires forall x :: f(x) == g(x)
  ensures f == g
{
}
