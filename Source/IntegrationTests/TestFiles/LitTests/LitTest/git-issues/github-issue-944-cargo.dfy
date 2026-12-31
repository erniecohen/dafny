// RUN: %exits-with 3 %run --no-verify --target rs --enforce-determinism "%s" --input "%S/Inputs/github_issue_944_cargo.rs" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: error\[E0308\]: mismatched types

// When cargo fails, Dafny prints its error

module {:extern "Native"} Native {
  function {:extern "Answer"} Answer(): bool
}

method Main() {
  print Native.Answer(), "\n";
}
