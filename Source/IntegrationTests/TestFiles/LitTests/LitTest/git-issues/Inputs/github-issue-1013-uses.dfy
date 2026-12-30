// Other uses of the members of a trait for a receiver of a newtype.  Each lemma, function and method called N must fail.
// Some of these were already rejected before issue 1013 was fixed.
trait Tr {
  predicate IsQ() { this is Q }
  least predicate Least(n: nat) { this is Q && (n == 0 || Least(n - 1)) }
  greatest predicate Greatest(n: nat) { this is Q && Greatest(n + 1) }
  function Let(): bool { var t := this; t is Q }
  function Pass(): bool { G(this) }
  function Lambda(): bool { (() => this is Q)() }
  function Match(): int { match (this, 1) case (t, _) => if t is Q then 1 else 2 }
  function Cast(): int requires this is Q { (this as Q) as int }
  opaque function Opaque(): bool { this is Q }
  ghost function Equal(t: Tr): bool { this == t && t is Q }
  ghost function InSet(): bool { this in (set t: Tr | t == this && t is Q) }
  const c: bool := this is Q
  method M() requires this is Q {}
  lemma OnlyQ(n: nat) requires this is Q {}
  lemma V() returns (b: bool) requires this is Q ensures b { b := true; }
  lemma R() returns (b: bool) ensures b == (this is Q) { b := this is Q; }
}
function G(t: Tr): bool { t is Q }
newtype Q extends Tr = x: int | 0 <= x < 100
newtype QQ extends Tr = q: Q | q < 50

lemma NLeast(q: QQ) { assert q.Least(0); }
lemma NGreatest(q: QQ) { assert q.Greatest(0); }
lemma NLet(q: QQ) { assert q.Let(); }
lemma NPass(q: QQ) { assert q.Pass(); }
lemma NLambda(q: QQ) { assert q.Lambda(); }
lemma NMatch(q: QQ) { assert q.Match() == 1; }
lemma NCast(q: QQ) { var i := q.Cast(); }
lemma NOpaque(q: QQ) { reveal q.Opaque(); assert q.Opaque(); }
lemma NEqual(q: QQ) { assert q.Equal(q); }
lemma NInSet(q: QQ) { assert q.InSet(); }
lemma NConst(q: QQ) { assert q.c; }
method NCall(q: QQ) { q.M(); }
lemma NForall() { forall q: QQ { q.OnlyQ(1); } }
ghost function NStmt(q: QQ): int { q.OnlyQ(1); 5 }
lemma NValue(q: QQ) { var f := q.Cast; assert f.requires(); }
lemma NResult(q: QQ) { var b := q.R(); assert b; }
ghost function NBinding(q: QQ): int { var b := q.R(); assert b; 1 }
ghost function NBindingOfV(q: QQ): bool { var b := q.V(); b }
