// See ../github-issue-896.dfy. With --legacy-unchecked-const-proofs, these wrong proofs verify.

const Expected: nat := assert false by { expect false; } -1

method {:extern} External() returns (r: int) ensures false
const Called: nat := assert false by { var r := External(); } -1

lemma False() ensures false { assert Expected == -1; }
