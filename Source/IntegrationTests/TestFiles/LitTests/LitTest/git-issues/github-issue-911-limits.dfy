// RUN: %exits-with 2 %verify --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh --general-traits=datatype --general-newtypes "%s" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-911-limits/accepted.dfy" >> "%t"
// RUN: echo "time limits: an ordinary one, the largest, and one more" >> "%t"
// RUN: %exits-with 4 %verify --verification-time-limit 10 "%S/Inputs/github-issue-911-limits/program.dfy" >> "%t"
// RUN: %exits-with 4 %verify --verification-time-limit 4294967 "%S/Inputs/github-issue-911-limits/program.dfy" >> "%t"
// RUN: %exits-with 1 %verify --verification-time-limit 4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %exits-with 1 %verify --verification-time-limit 4294967295 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: echo "in a project file" >> "%t"
// RUN: %exits-with 4 %baredafny verify --use-basename-for-filename --show-snippets:false "%S/Inputs/github-issue-911-limits/time-maximum.toml" >> "%t"
// RUN: %exits-with 1 %baredafny verify --use-basename-for-filename --show-snippets:false "%S/Inputs/github-issue-911-limits/time-over.toml" >> "%t"
// RUN: echo "in the old command line" >> "%t"
// RUN: %exits-with 4 %baredafny /compile:0 /useBaseNameForFileName /timeLimit:4294967 "%S/Inputs/github-issue-911-limits/program.dfy" >> "%t"
// RUN: %exits-with 1 %baredafny /compile:0 /useBaseNameForFileName /timeLimit:4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %exits-with 1 %baredafny /compile:0 /useBaseNameForFileName /smokeTimeout 4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %exits-with 1 %baredafny /compile:0 /useBaseNameForFileName /vcsFinalAssertTimeout:4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %exits-with 1 %baredafny /compile:0 /useBaseNameForFileName /vcsKeepGoingTimeout:4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: echo "in --boogie" >> "%t"
// RUN: %exits-with 4 %verify --boogie "/timeLimit:4294967 /rlimit:4294967295" "%S/Inputs/github-issue-911-limits/program.dfy" >> "%t"
// RUN: %exits-with 1 %verify --boogie /timeLimit:4294968 "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %exits-with 1 %verify --boogie "/rlimit:5e9 /timeLimit:10" "%S/Inputs/github-issue-911-limits/program.dfy" 2>> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/911): a time limit above 4294967 seconds crashed the verifier,
// and a resource count that could not be parsed was reported, but the program was then verified with another limit.

method {:resource_limit "5e9"} TooLarge(x: int) requires x > 0 { assert x > -1; } // error: more than 32 bits

@ResourceLimit("5e9")
method AtTooLarge(x: int) requires x > 0 { assert x > -1; } // error

method {:resource_limit "4294967296"} JustTooLarge() { } // error

method {:resource_limit "2147483648"} FitsUnsigned() { } // error: only 31 bits are available

method {:resource_limit "many"} Word() { } // error

method {:resource_limit ""} Empty() { } // error

method {:resource_limit "-1"} Negative() { } // error

method {:resource_limit "1e-1"} Fraction() { } // error

method {:resource_limit "{0}"} Braces() { } // error

function {:resource_limit "5e9"} Function(): int { 3 } // error

method {:rlimit -1} NegativeThousands() { } // error: this crashed the translation
