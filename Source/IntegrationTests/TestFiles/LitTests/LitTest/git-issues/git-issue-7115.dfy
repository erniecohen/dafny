// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"
// RUN: %verify --type-system-refresh --general-traits=datatype --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// The prefix lemma of an extreme lemma has an implicit parameter named _k. In the copied specification it would hide a
// destructor with that name.

greatest predicate Q[nat](n: int) { n >= 0 }

datatype D = D(_k: int) {
  greatest lemma G[nat]() // error
    ensures Q(_k)
  {
  }

  greatest predicate P() { _k >= 0 } // error

  least predicate L() { _k >= 0 } // error

  lemma Ordinary()
    requires _k >= 0
    ensures Q(_k)
  {
  }
}

method Main() {
  var d := D(-1);
  d.G();
  assert d._k >= 0;
  assert false;
}

datatype E = E(k: int) {
  greatest lemma G[nat]()
    requires k >= 0
    ensures Q(k)
  {
  }
}
