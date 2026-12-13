// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/rprint-no-ghost.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t-work" > "%t-check"
// RUN: %OutputCheck --file-to-check "%t-check" "%s"
// CHECK: filtered resolved printing: [0-9]+ commands, [0-9]+ VC records: PASS

method Main() { }
