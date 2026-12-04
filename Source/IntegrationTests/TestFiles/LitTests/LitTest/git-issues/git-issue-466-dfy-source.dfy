// RUN: %verify --type-system-refresh --member-invariants --recursive-modules "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-dfy-source.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t-work" > "%t-check"
// RUN: %OutputCheck --file-to-check "%t-check" "%s"
// CHECK: proof-preserving Dafny source: [0-9]+ commands, [0-9]+ VC records: PASS

module ProofA {
  import ProofB
  import Facts
  export reveals *
  export Public reveals NonZero provides Quot, Copy
  type NonZero = x: int | x != 0 witness 1

  function Count(n: nat): nat {
    if n == 0 then 0 else 1 + ProofB.Count(n - 1)
  }

  method Quot(n: int) returns (q: int)
    requires n != 0
    ensures q == 12 / n
  { q := 12 / n; }

  method Copy(n: nat) returns (r: nat)
    ensures r == n
  {
    Facts.Zero();
    var i := 0;
    r := 0;
    while i < n
      invariant 0 <= i <= n
      invariant r == i
      decreases n - i
    { i := i + 1; r := r + 1; }
  }
}
module ProofB {
  import ProofA
  function Count(n: nat): nat {
    if n == 0 then 0 else 1 + ProofA.Count(n - 1)
  }
}
// Proof dependencies must survive even when they contribute no executable code.
module {:compile false} Facts {
  lemma Zero() ensures 0 == 0 { }
}
module ProofClient {
  import API = ProofA`Public
  import ProofB
  method Main() {
    var f: int -> int := _ => 7;
    assert f(0) == 7;
    var n: API.NonZero := 3;
    var q := API.Quot(n);
    var r := API.Copy(5);
    assert q == 4 && r == 5;
    print q, " ", r, " ", ProofB.Count(3), "\n";
  }
}
