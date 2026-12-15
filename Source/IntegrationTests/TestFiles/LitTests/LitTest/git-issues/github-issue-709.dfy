// Paired real-solver runs with per-module output and logs; not a singleton verdict-planner command.
// RUN: python3 "%repositoryRoot/.github/review/in-place-translation.py" "%t.runs" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%repositoryRoot/Scripts/generate-import-closure.py" > "%t"
// RUN: %diff "%s.expect" "%t"
// UNSUPPORTED: windows

// https://github.com/erniecohen/dafny/issues/709: --in-place-translation gives each module's
// Boogie program the state of its copy without copying it.
module A {
  datatype D = Zero | Value(n: int) | Pair(left: D, right: D)
  function F(x: int): int { x + 1 }
  function Closure(): int -> int { F }
  function Size(d: D): nat {
    match d
    case Zero => 0
    case Value(_) => 1
    case Pair(l, r) => 1 + Size(l) + Size(r)
  }
  function Id<T>(x: T): T { x }
}
module B {
  import X = A
  lemma Good(x: int, d: X.D)
    ensures X.Closure()(x) == x + 1
    ensures d.Pair? ==> X.Size(d) > X.Size(d.left)
    ensures X.Id(d) == d
  {}
  lemma Aliases(d: X.D) ensures d.Value? ==> d == X.Value(d.n) {}
  method Array<T>(f: int -> T) returns (a: array<T>)
    requires forall x :: 0 <= x < 3 ==> f.requires(x)
    ensures a.Length == 3
  { a := new T[3](f); }
  method Loop(n: nat) returns (s: seq<int>)
    ensures |s| == n
  {
    s := [];
    var i := 0;
    while i < n
      invariant i <= n && |s| == i
    {
      s := s + [i];
      i := i + 1;
    }
  }
  lemma Bad() { assert false; }
}
