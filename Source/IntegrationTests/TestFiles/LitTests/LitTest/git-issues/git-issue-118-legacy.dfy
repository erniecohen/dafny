// RUN: %verify "%s" > "%t.verify"
// RUN: %diff "%s.expect" "%t.verify"
// RUN: %exits-with 0 %dafny /compile:0 /vcsCores:2 /deprecation:0 "%s" > "%t"
// RUN: %exits-with 0 %baredafny build "%s" --target lib --cores 2 --solver-path "%review-z3" --output "%t.doo" >> "%t"
// RUN: %exits-with 0 %baredafny run "%s" --target cs --cores 2 --solver-path "%review-z3" >> "%t"
// RUN: %exits-with 0 %baredafny run "%s" --no-verify --target cs --cores 2 --solver-path "%review-z3" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// RUN: %exits-with 4 %baredafny build "%S/git-issue-118-stream.dfy" --target lib --cores 2 --solver-path "%review-z3" --output "%t.negative.doo" > "%t.negative"
// CHECK: Dafny program verifier finished with 1 verified, 0 errors
// CHECK: Dafny program verifier finished with 1 verified, 0 errors
// CHECK: legacy boundary
// CHECK: legacy boundary

method Main() {
  assert 1 + 1 == 2;
  print "legacy boundary\n";
}
