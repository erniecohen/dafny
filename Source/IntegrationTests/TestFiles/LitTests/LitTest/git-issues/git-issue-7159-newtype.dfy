// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %verify --type-system-refresh --general-traits=full --general-newtypes --allow-warnings --legacy-resolver-checks "%s" > "%t"
// RUN: %diff "%s.legacy.expect" "%t"

// Like git-issue-7159.dfy, for a newtype, and for one that inherits its lemma

least predicate Even(n: int) {
  n == 0 || Even(n - 2)
}

trait T {
  least lemma L(n: int)
    requires n == 0 || Even(n - 2)
    decreases n, 1
}

least lemma Helper(n: int)
  requires Even(n)
  decreases n, 0
{
  if t: T {:trigger} :| true {
    t.L(n);
  }
}

newtype Base extends T = int {
  least lemma L(n: int) // error: precondition of the prefix lemma
    requires Even(n) || false // (the disjunction avoids a second error for the same condition)
    decreases n, 1
  {
    Helper#[_k](n);
  }
}

newtype Derived extends T = b: Base | b < 10 // error: the same, for the inherited lemma
