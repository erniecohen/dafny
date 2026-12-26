// Under --modular-termination, a library records the options that can change what its verification proved, and a
// client must use the same values. These options were not recorded, and the client accepted the library without a
// message, https://github.com/erniecohen/dafny/issues/956.
// RUN: echo "the library builds" > "%t"
// RUN: %exits-with 0 %baredafny build -t:lib --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --cores 1 --modular-termination --type-system-refresh --general-traits=full --general-newtypes --member-invariants --legacy-boxed-newtype-obligations --legacy-unchecked-member-invariant-proofs --legacy-member-invariant-dependence --output "%t.doo" "%s" >> "%t"
// RUN: echo "a client with other options refuses it" >> "%t"
// RUN: %exits-with 1 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --cores 1 --modular-termination --type-system-refresh --general-traits=full --general-newtypes --member-invariants --library "%t.doo" "%S/Inputs/github-issue-956-client.dfy" >> "%t"
// RUN: echo "a client with one of the options refuses it" >> "%t"
// RUN: %exits-with 1 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --cores 1 --modular-termination --type-system-refresh --general-traits=full --general-newtypes --member-invariants --legacy-boxed-newtype-obligations --library "%t.doo" "%S/Inputs/github-issue-956-client.dfy" >> "%t"
// RUN: echo "control: a client with the same options accepts it" >> "%t"
// RUN: %exits-with 0 %baredafny verify --use-basename-for-filename --show-snippets:false --standard-libraries:false --solver-path %review-z3 --cores 1 --modular-termination --type-system-refresh --general-traits=full --general-newtypes --member-invariants --legacy-boxed-newtype-obligations --legacy-unchecked-member-invariant-proofs --legacy-member-invariant-dependence --library "%t.doo" "%S/Inputs/github-issue-956-client.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

module Lib {
  function Twice(n: nat): nat { 2 * n }

  lemma TwiceIsEven(n: nat)
    ensures Twice(n) % 2 == 0
  {
  }
}
