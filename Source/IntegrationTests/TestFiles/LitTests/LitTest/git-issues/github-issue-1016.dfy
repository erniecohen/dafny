// RUN: %audit "%s" > "%t"
// RUN: %exits-with 3 %baredafny build "%s" --target lib --modular-termination --use-basename-for-filename --cores 2 --solver-path "%review-z3" --output "%t.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/1016): {:selective_checking} assumes the assertions that no
// {:start_checking_here} reaches, so the auditor lists each declaration that has it, and no other, and a library with
// one gets no termination record.

lemma {:selective_checking} Lemma() ensures false { }
function {:selective_checking} F(): int ensures false { 0 }
const {:selective_checking} c: nat := -1
type {:selective_checking} T = x: int | false witness 0
method {:selective_checking} M(x: int) {
  assert x == 1;
  assert {:start_checking_here} true;
  assert x == x;
}

lemma Checked() ensures 1 + 1 == 2 { }
const d: nat := 1
