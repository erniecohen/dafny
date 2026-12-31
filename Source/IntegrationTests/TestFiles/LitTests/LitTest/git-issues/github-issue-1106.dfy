// RUN: %exits-with 0 %baredafny build -t:lib --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --modular-termination --output "%t.plain.doo" "%S/Inputs/github-issue-1106-library.dfy" > "%t"
// RUN: %exits-with 0 %baredafny build -t:lib --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --modular-termination --output "%t.rprint.doo" --rprint "%t.library.dfy" "%S/Inputs/github-issue-1106-library.dfy" >> "%t"
// RUN: %exits-with 0 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --modular-termination --library "%t.plain.doo" --rprint "%t.client.dfy" "%s" >> "%t"
// RUN: %exits-with 0 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --modular-termination --library "%t.rprint.doo" "%s" >> "%t"
// RUN: %exits-with 0 %baredafny build -t:lib --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --output "%t.ordinary.doo" --rprint "%t.library.dfy" "%S/Inputs/github-issue-1106-library.dfy" >> "%t"
// RUN: %exits-with 0 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --library "%t.ordinary.doo" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// --rprint changed the program text that a library stores and is checked against: --modular-termination refused to
// build a library, or said that a library had been modified, and an ordinary library could not be loaded.

module Client {
  import Lib
  lemma M(n: nat) ensures Lib.F(n) == 0 { Lib.L(n); }
}
