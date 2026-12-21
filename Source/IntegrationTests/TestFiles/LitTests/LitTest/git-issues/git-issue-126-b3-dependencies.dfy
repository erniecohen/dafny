// RUN: %verify --solver-path "%review-z3" "%s" > "%t"
// RUN: rm -rf "%t.dir"
// RUN: mkdir -p "%t.dir"
// RUN: cp -r "%S/Inputs/git-issue-126-b3-dependencies/." "%t.dir"
// RUN: cp "%s" "%t.dir/good/lib.dfy"
// RUN: %verify --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --library "%t.dir/good/dfyconfig.toml" "%t.dir/root.dfy" >> "%t"
// RUN: %exits-with 1 %verify --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --library "%t.dir/bad/dfyconfig.toml" "%t.dir/root.dfy" >> "%t"
// RUN: %exits-with 1 %verify --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" --library "%t.dir/outside/dfyconfig.toml" "%t.dir/root.dfy" >> "%t"
// RUN: %verify --solver-path "%review-z3" --library "%t.dir/outside/dfyconfig.toml" "%t.dir/root.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %verify --solver-path "%review-z3" --b3-worker "%binaryDir/DafnyB3.Worker.dll" --library "%t.dir/good/dfyconfig.toml" --log-format "json;LogFileName=%t.dir/mixed.json" --log-format "csv;LogFileName=%t.dir/mixed.csv" "%t.dir/dfyconfig.toml" > "%t"
// RUN: cat "%t.dir/mixed.json" "%t.dir/mixed.csv" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"

// CHECK: "name": "Lib.L \(correctness\)"
// CHECK: "backend": "boogie"
// CHECK: "name": "Root.M \(correctness\)"
// CHECK: "backend": "b3"
// CHECK: "Lib.L \(correctness\)",Correct,[^,]+,[1-9][0-9]*,unavailable,boogie,
// CHECK: "Root.M \(correctness\)",Verified,[^,]+,[1-9][0-9]*,unavailable,b3,

// A project dependency is built with B3 when B3 is chosen on the command line (issue 126, P9 M5). This
// library verifies, so the root verifies against it. A false lemma fails the dependency's build, and a library
// outside the B3 fragment fails it too, although native verification, chosen by default, proves it.

module Lib {
  function F(): int { 1 }
  lemma L() ensures F() == 1 {}
}
