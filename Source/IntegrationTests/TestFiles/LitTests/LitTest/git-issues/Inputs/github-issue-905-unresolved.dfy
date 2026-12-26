// The attributes of a match statement and of the ensures clauses of a forall statement are resolved like any others.

method MatchAttribute(n: nat) {
  match {:myAttribute undefined} n { // error: unresolved identifier
    case _ =>
  }
}

lemma ForallEnsuresAttribute() {
  forall i: int
    ensures {:myAttribute undefined} i == i // error: unresolved identifier
  {
  }
}
